"""Regression tests for the registered library and its complete local source boundary.

Every mutation stays in a temporary fixture. The pinned dependency tree is
represented by a small dummy cache so the tests do not read or modify mathlib.
"""

from __future__ import annotations

from contextlib import redirect_stdout
import io
import hashlib
import json
import re
from pathlib import Path
import tempfile
import subprocess
import unittest
from unittest.mock import patch

from scripts import catalog, check


ROOT_SOURCE = "module\npublic import ELU.Sample\n"
SAMPLE_SOURCE = "module\nnamespace ELU\ndef value : Nat := 1\ntheorem value_eq : value = 1 := rfl\nend ELU\n"


class LibraryRegressionTests(unittest.TestCase):
    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory(prefix="elu-scaffold-test-")
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.write("ELU.lean", ROOT_SOURCE)
        self.write("scripts/Audit.lean", "import ELU\n")
        self.write("examples/Smoke.lean", "import ELU\nexample (x : ℝ) : x + 0 = x := add_zero x\n")
        self.registry = {
            "schema_version": 2, "stage": "library", "package_version": "1.2.3",
            "authored_theorem_count": 1, "definition_count": 1,
            "modules": [], "results": [{"id": "fixture", "lean_files": ["ELU/Sample.lean"],
                "result_card": "docs/results/fixture.md"}],
        }
        self.write("docs/results/fixture.md", "# Test fixture\n")
        self.register_module("ELU/Sample.lean", SAMPLE_SOURCE, ["ELU.value_eq"], ["ELU.value"])
        root_patch = patch.object(check, "ROOT", self.root)
        root_patch.start()
        self.addCleanup(root_patch.stop)

    def write(self, relative: str, text: str) -> None:
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def register_module(self, relative: str, source: str, declarations=None, definitions=None) -> None:
        self.write(relative, source)
        self.registry["modules"].append({
            "lean_file": relative, "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
            "declarations": declarations or [], "definitions": definitions or [],
            "source_provenance": {
                "kind": "extracted", "lean_file": relative,
                "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
                "code_sha256": check.code_digest(source),
            },
        })
        if relative not in self.registry["results"][0]["lean_files"]:
            self.registry["results"][0]["lean_files"].append(relative)
        self.write_registry(self.registry)

    def write_registry(self, registry: dict) -> None:
        self.write("registry/results.json", json.dumps(registry))

    def validate(self) -> str:
        output = io.StringIO()
        with redirect_stdout(output):
            check.check_inventory()
        return output.getvalue()

    def test_registered_library_passes_without_traversing_dependency_cache(self) -> None:
        self.write(".lake/packages/mathlib/Mathlib/Existing.lean", "theorem dependency := True.intro\n")
        self.write(".lake/build/Temporary.lean", "axiom cache_marker : False\n")
        self.assertIn("1 authored theorems and 1 definitions/structures", self.validate())

    def test_nested_comments_and_strings_do_not_create_false_proof_findings(self) -> None:
        self.write("ELU.lean", ROOT_SOURCE + "/- sorry /- axiom -/ admit -/\n-- native_decide\n")
        self.write("examples/Smoke.lean", 'import ELU\n#check "sorry axiom native_decide"\n')
        self.assertIn("1 authored theorems and 1 definitions/structures", self.validate())

    def test_imported_helper_outside_library_is_rejected_with_or_without_source(self) -> None:
        self.write("ELU.lean", ROOT_SOURCE + "public import Helpers\n")
        with self.assertRaisesRegex(RuntimeError, "Import outside maintained modules"):
            self.validate()
        self.write("Helpers.lean", "theorem helper : True := True.intro\n")
        with self.assertRaisesRegex(RuntimeError, "Lean source outside maintained locations: Helpers"):
            self.validate()

    def test_unimported_extra_local_lean_source_is_rejected(self) -> None:
        self.write("docs/Hidden.lean", "theorem hidden : True := True.intro\n")
        with self.assertRaisesRegex(RuntimeError, "Lean source outside maintained locations"):
            self.validate()

    def test_library_cannot_import_diagnostics_or_examples(self) -> None:
        for folder in ["scripts", "examples"]:
            with self.subTest(folder=folder):
                self.write(f"{folder}/Helper.lean", "theorem helper : True := True.intro\n")
                self.write("ELU.lean", ROOT_SOURCE + f"public import {folder}.Helper\n")
                with self.assertRaisesRegex(RuntimeError, "Library import outside audited ELU modules"):
                    self.validate()
                for prefix in ["public meta import", "meta import"]:
                    with self.subTest(prefix=prefix):
                        self.write("ELU.lean", ROOT_SOURCE + f"{prefix} {folder}.Helper\n")
                        with self.assertRaisesRegex(RuntimeError, "Meta imports are unsupported"):
                            self.validate()

    def test_all_local_modules_need_exactly_one_public_root_import(self) -> None:
        self.register_module("ELU/Empty.lean", "module\nnamespace ELU\nend ELU\n")
        with self.assertRaisesRegex(RuntimeError, "Root import mismatch"):
            self.validate()
        self.write("ELU.lean", ROOT_SOURCE + "public import ELU.Empty\n")
        self.assertIn("2 ELU submodules", self.validate())
        for imports in ["import ELU.Empty\n", "public import ELU.Empty\npublic import ELU.Empty\n"]:
            with self.subTest(imports=imports):
                self.write("ELU.lean", ROOT_SOURCE + imports)
                with self.assertRaisesRegex(RuntimeError, "public and appear exactly once"):
                    self.validate()

    def test_library_stage_and_authored_root_boundary_are_required(self) -> None:
        for registry in [
            {"schema_version": 1, "stage": "scaffold", "results": []},
            dict(self.registry, stage="scaffold"),
            dict(self.registry, results=[]),
        ]:
            with self.subTest(registry=registry):
                self.write_registry(registry)
                with self.assertRaises(RuntimeError):
                    self.validate()
        self.write_registry(self.registry)
        self.write("ELU.lean", ROOT_SOURCE + "namespace ELU\ndef new_value : Nat := 1\nend ELU\n")
        with self.assertRaisesRegex(RuntimeError, "root must contain imports"):
            self.validate()

    def test_proof_shortcuts_and_scratch_imports_are_rejected(self) -> None:
        for construct in ["sorry", "admit", "axiom bad : False", "native_decide", "sorryAx"]:
            with self.subTest(construct=construct):
                self.write("examples/Smoke.lean", "import ELU\n" + construct + "\n")
                with self.assertRaisesRegex(RuntimeError, "Forbidden proof construct"):
                    self.validate()
        self.write("examples/Smoke.lean", "import ELU\nimport Scratch.Experiment\n")
        with self.assertRaisesRegex(RuntimeError, "Scratch import"):
            self.validate()


    def test_registered_module_coverage_is_exact(self) -> None:
        self.registry["modules"] = []
        self.write_registry(self.registry)
        with self.assertRaisesRegex(RuntimeError, "nonempty module records"):
            self.validate()

    def test_source_hash_drift_is_rejected(self) -> None:
        self.write("ELU/Sample.lean", SAMPLE_SOURCE + "\n")
        with self.assertRaisesRegex(RuntimeError, "Source hash mismatch"):
            self.validate()

    def test_changing_proof_and_current_hash_does_not_rewrite_provenance(self) -> None:
        changed = SAMPLE_SOURCE.replace(":= rfl", ":= by rfl")
        self.write("ELU/Sample.lean", changed)
        self.registry["modules"][0]["source_sha256"] = hashlib.sha256(changed.encode()).hexdigest()
        self.write_registry(self.registry)
        with self.assertRaisesRegex(RuntimeError, "Code fingerprint mismatch"):
            self.validate()

    def test_wrong_authored_names_kinds_and_counts_are_rejected(self) -> None:
        for field, value in [("declarations", ["ELU.wrong"]), ("definitions", ["ELU.value_eq"])]:
            with self.subTest(field=field):
                old = self.registry["modules"][0][field]
                self.registry["modules"][0][field] = value
                self.write_registry(self.registry)
                with self.assertRaisesRegex(RuntimeError, "declaration inventory mismatch"):
                    self.validate()
                self.registry["modules"][0][field] = old
        self.registry["authored_theorem_count"] = 2
        self.write_registry(self.registry)
        with self.assertRaisesRegex(RuntimeError, "counts do not match"):
            self.validate()

    def test_wrong_origin_and_missing_result_card_are_rejected(self) -> None:
        origin = self.registry["modules"][0]["source_provenance"]
        origin["kind"] = "other"
        self.write_registry(self.registry)
        with self.assertRaisesRegex(RuntimeError, "Unreviewed extraction provenance"):
            self.validate()
        origin["kind"] = "extracted"
        self.registry["results"][0]["result_card"] = "docs/results/missing.md"
        self.write_registry(self.registry)
        with self.assertRaisesRegex(RuntimeError, "Result card path"):
            self.validate()

    def test_unregistered_authored_declaration_is_rejected_after_hash_update(self) -> None:
        changed = SAMPLE_SOURCE.replace("end ELU", "theorem extra : True := True.intro\nend ELU")
        self.write("ELU/Sample.lean", changed)
        self.registry["modules"][0]["source_sha256"] = hashlib.sha256(changed.encode()).hexdigest()
        self.write_registry(self.registry)
        with self.assertRaisesRegex(RuntimeError, "declaration inventory mismatch"):
            self.validate()

    def add_second_module(self) -> None:
        source = ("module\npublic import ELU.Sample\nnamespace ELU\n"
                  "def secondValue : Nat := value + 1\n"
                  "theorem secondValue_eq : secondValue = 2 := rfl\nend ELU\n")
        self.register_module("ELU/Second.lean", source, ["ELU.secondValue_eq"],
                             ["ELU.secondValue"])
        self.registry["authored_theorem_count"] = 2
        self.registry["definition_count"] = 2
        self.write_registry(self.registry)
        self.write("ELU.lean", ROOT_SOURCE + "public import ELU.Second\n")

    def test_qualified_names_and_abbreviations_require_exact_registration(self) -> None:
        source = ("module\nnamespace ELU.Group\nabbrev value : Nat := 1\n"
                  "theorem value.eq : value = 1 := rfl\nend ELU.Group\n")
        module = self.registry["modules"][0]
        module["source_provenance"] = {"kind": "native"}
        module["definitions"] = ["ELU.Group.value"]
        module["declarations"] = ["ELU.Group.value.eq"]
        self.write(module["lean_file"], source)
        module["source_sha256"] = hashlib.sha256(source.encode()).hexdigest()
        self.write_registry(self.registry)
        self.assertIn("1 authored theorems", self.validate())
        module["declarations"] = ["ELU.Group.value"]
        self.write_registry(self.registry)
        with self.assertRaisesRegex(RuntimeError, "declaration inventory mismatch"):
            self.validate()
        for bad in ["Other.Group", "ELUGroup", "ELU..Group", "ELU.Group\nnamespace ELU"]:
            changed = source.replace("ELU.Group", bad)
            self.write(module["lean_file"], changed)
            module["source_sha256"] = hashlib.sha256(changed.encode()).hexdigest()
            self.write_registry(self.registry)
            with self.assertRaisesRegex(RuntimeError, "Expected one ELU namespace"):
                self.validate()

    def test_native_module_shares_inventory_and_source_checks(self) -> None:
        self.add_second_module()
        module = self.registry["modules"][1]
        module["source_provenance"] = {"kind": "native"}
        self.write_registry(self.registry)
        self.assertIn("2 authored theorems", self.validate())
        original = (self.root / module["lean_file"]).read_text()
        self.write(module["lean_file"], original.replace(":= rfl", ":= by rfl"))
        with self.assertRaisesRegex(RuntimeError, "Source hash mismatch"):
            self.validate()
        self.write(module["lean_file"], original)
        module["declarations"] = []
        self.write_registry(self.registry)
        with self.assertRaisesRegex(RuntimeError, "declaration inventory mismatch"):
            self.validate()

    def test_ambiguous_or_missing_provenance_is_rejected(self) -> None:
        module = self.registry["modules"][0]
        for provenance in [None, {}, {"kind": "other"}, dict(module["source_provenance"], kind="native")]:
            with self.subTest(provenance=provenance):
                module["source_provenance"] = provenance
                self.write_registry(self.registry)
                with self.assertRaisesRegex(RuntimeError, "Unreviewed extraction provenance"):
                    self.validate()

    def test_extracted_module_cannot_be_relabeled_native(self) -> None:
        self.register_module("ELU/Algebra/FWL.lean", "module\nnamespace ELU\nend ELU\n")
        self.write("ELU.lean", ROOT_SOURCE + "public import ELU.Algebra.FWL\n")
        self.registry["modules"][-1]["source_provenance"] = {"kind": "native"}
        self.write_registry(self.registry)
        with self.assertRaisesRegex(RuntimeError, "cannot be relabeled"):
            self.validate()

    def test_version_must_be_numeric_and_match_lake(self) -> None:
        self.write("lean-toolchain", check.LEAN_VERSION)
        self.write("lake-manifest.json", json.dumps({
            "name": "ELU", "packages": [
                {"name": "mathlib", "type": "git", "rev": check.MATHLIB_REVISION}
            ],
        }))
        for version in ["0.9.4", "1.0.0", "12.10.12", "1.0", "foo", "01.2.3"]:
            with self.subTest(version=version):
                self.write("lakefile.toml", f'name = "ELU"\nversion = "{version}"\n'
                           f'[[require]]\nname = "mathlib"\nrev = "{check.MATHLIB_REVISION}"\n')
                self.write_registry(dict(self.registry, package_version=version))
                if version in ["0.9.4", "1.0.0", "12.10.12"]:
                    check.check_pins()
                    self.write_registry(self.registry)
                    with self.assertRaisesRegex(RuntimeError, "differs from lakefile"):
                        check.check_pins()
                else:
                    with self.assertRaisesRegex(RuntimeError, "numeric"):
                        check.check_pins()

    def test_code_fingerprint_preserves_strings_and_ignores_documentation(self) -> None:
        code = 'def s := "a /- value -/"'
        self.assertEqual(check.code_digest(code), check.code_digest("/- docs -/\n" + code))
        self.assertNotEqual(check.code_digest(code), check.code_digest(code.replace("a ", "b ")))

    def test_distinct_modules_retain_their_own_source_records(self) -> None:
        first = json.loads(json.dumps(self.registry["modules"][0]))
        self.add_second_module()
        self.assertEqual(self.registry["modules"][0], first)
        self.assertNotEqual(first["source_provenance"]["source_sha256"],
                            self.registry["modules"][1]["source_provenance"]["source_sha256"])
        self.assertIn("2 authored theorems and 2 definitions/structures", self.validate())

    def test_extracted_modules_require_valid_source_hashes(self) -> None:
        for digest in ["", "abcd", None, "a" * 63, "G" * 64]:
            with self.subTest(digest=digest):
                self.registry["modules"][0]["source_provenance"]["source_sha256"] = digest
                self.write_registry(self.registry)
                with self.assertRaisesRegex(RuntimeError, "Unreviewed extraction provenance"):
                    self.validate()

    def test_each_extraction_uses_its_own_code_fingerprint(self) -> None:
        self.add_second_module()
        self.registry["modules"][1]["source_provenance"]["code_sha256"] = (
            self.registry["modules"][0]["source_provenance"]["code_sha256"])
        self.write_registry(self.registry)
        with self.assertRaisesRegex(RuntimeError, "Code fingerprint mismatch in ELU/Second"):
            self.validate()

    def test_extraction_source_path_cannot_be_substituted(self) -> None:
        self.add_second_module()
        self.registry["modules"][1]["source_provenance"]["lean_file"] = "ELU/Sample.lean"
        self.write_registry(self.registry)
        with self.assertRaisesRegex(RuntimeError, "Unreviewed extraction provenance for ELU/Second"):
            self.validate()

    def test_direct_lean_compilation_rejects_warning_with_success_exit(self) -> None:
        warning = json.dumps({"severity": "warning", "kind": "Lean.deprecatedModuleExt"})
        completed = subprocess.CompletedProcess(["lean"], 0, warning + "\n")
        with patch.object(check.subprocess, "run", return_value=completed), redirect_stdout(io.StringIO()):
            with self.assertRaisesRegex(RuntimeError, "warning or error diagnostic"):
                check.run("lean", "--json", reject_lean_warnings=True)

    def test_direct_lean_compilation_accepts_info_and_rejects_nonzero_exit(self) -> None:
        for status in [0, 1]:
            completed = subprocess.CompletedProcess(
                ["lean"], status, json.dumps({"severity": "information"}) + "\n"
            )
            with self.subTest(status=status), patch.object(check.subprocess, "run", return_value=completed), redirect_stdout(io.StringIO()):
                if status:
                    with self.assertRaises(subprocess.CalledProcessError):
                        check.run("lean", "--json", reject_lean_warnings=True)
                else:
                    check.run("lean", "--json", reject_lean_warnings=True)


class DocumentationTests(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(__file__).resolve().parents[1]
        self.registry = json.loads((self.root / "registry/results.json").read_text())
        self.protected = json.loads((self.root / "registry/compatibility.json").read_text())

    def test_guide_links_cover_all_registered_results_and_examples(self) -> None:
        index = self.root / "docs/results/README.md"
        paths = set()
        for guide in re.findall(r"\]\((topics/[^)#]+\.md)\)", index.read_text()):
            subject = index.parent / guide
            for link in re.findall(r"\]\((?!https?://)([^)#]+)(?:#[^)]+)?\)", subject.read_text()):
                path = (subject.parent / link).resolve()
                self.assertTrue(path.is_file(), path)
                paths.add(path)
        for item in self.registry["results"]:
            self.assertIn((self.root / item["result_card"]).resolve(), paths)
            for example in item["catalog"]["examples"]:
                self.assertIn((self.root / example).resolve(), paths)
        readme = (self.root / "README.md").read_text()
        self.assertIn('git = "https://github.com/DavidRitzwoller/EconometricsLeanUtilities.git"', readme)
        self.assertIn('rev = "COMMIT"', readme)
        self.assertIn((self.root / "lean-toolchain").read_text().strip().split(":v")[-1], readme)
        catalog.check_catalog(self.root)

    def test_public_inventory_protects_paths_and_names(self) -> None:
        modules = self.protected["modules"]
        self.assertEqual(len(modules), 88)
        self.assertEqual(sum(len(m["declarations"]) for m in modules.values()), 389)
        self.assertEqual(sum(len(m["definitions"]) for m in modules.values()), 103)
        item = next(m for m in self.registry["modules"] if m["lean_file"] in modules
                    and modules[m["lean_file"]]["declarations"])
        path = item["lean_file"]
        item["declarations"].remove(modules[path]["declarations"][0])
        with self.assertRaisesRegex(RuntimeError, "Missing protected declarations"):
            catalog.check_compatibility(self.registry, self.protected)
        item["lean_file"] = "ELU/Moved.lean"
        with self.assertRaisesRegex(RuntimeError, "Missing protected module"):
            catalog.check_compatibility(self.registry, self.protected)

    def test_reserved_ids_cannot_be_assigned(self) -> None:
        self.registry["results"].append({"id": next(iter(self.protected["reserved"]))})
        with self.assertRaisesRegex(RuntimeError, "Reserved result"):
            catalog.check_compatibility(self.registry, self.protected)

    def test_development_guide_link(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "README.md").touch()
            (root / "AGENTS.md").write_text("[Missing](docs/Missing.md)\n")
            with self.assertRaisesRegex(RuntimeError, "Missing local link in AGENTS.md"):
                catalog.check_links(root)

    def test_replay_rejects_old_module_artifacts(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ELU/Area").mkdir(parents=True)
            (root / "ELU/Area/Result.lean").touch()
            check.check_replay_modules(root, before_build=True)
            with self.assertRaisesRegex(RuntimeError, "lake clean ELU"):
                check.check_replay_modules(root)
            cache = root / ".lake/build/lib/lean"
            (cache / "ELU/Area").mkdir(parents=True)
            (cache / "ELU.olean").touch()
            (cache / "ELU/Area/Result.olean").touch()
            check.check_replay_modules(root)
            (cache / "ELU/Result.olean").touch()
            with self.assertRaisesRegex(RuntimeError, "lake clean ELU"):
                check.check_replay_modules(root, before_build=True)
            with self.assertRaisesRegex(RuntimeError, "lake clean ELU"):
                check.check_replay_modules(root)

    def test_entry_and_example_must_belong_to_the_family(self) -> None:
        item = self.registry["results"][0]
        info = item["catalog"]
        with self.assertRaisesRegex(RuntimeError, "entry must name"):
            catalog.check_entry(item, {}, {}, self.root)
        locations = {info["entry"]: item["lean_files"][0]}
        info["examples"] = ["examples/Smoke.lean"]
        with self.assertRaisesRegex(RuntimeError, "import this family"):
            catalog.check_entry(item, locations, {}, self.root)

    def test_subject_tables_cannot_go_stale(self) -> None:
        item = self.registry["results"][0]
        entry = item["catalog"]["entry"]
        locations = {entry: next(m["lean_file"] for m in self.registry["modules"]
                                 if entry in m["declarations"] + m["definitions"])}
        table = catalog.tables([item], locations)
        self.assertIn(item["title"], table)
        self.assertIn(".lean#L", table)
        item["title"] += " (new title)"
        self.assertNotEqual(table, catalog.tables([item], locations))


if __name__ == "__main__":
    unittest.main()
