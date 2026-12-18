"""Regression tests for the empty scaffold and its complete local source boundary.

Every mutation stays in a temporary fixture. The pinned dependency tree is
represented by a small dummy cache so the tests do not read or modify mathlib.
"""

from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import tempfile
import subprocess
import unittest
from unittest.mock import patch

from scripts import check


ROOT_SOURCE = "module\npublic import Mathlib.Basic.Real.Basic\n"


class ScaffoldRegressionTests(unittest.TestCase):
    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory(prefix="elu-scaffold-test-")
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.write("ELU.lean", ROOT_SOURCE)
        self.write("scripts/Audit.lean", "import ELU\n")
        self.write("examples/Smoke.lean", "import ELU\nexample (x : ℝ) : x + 0 = x := add_zero x\n")
        self.registry = {"schema_version": 1, "stage": "scaffold", "results": []}
        self.write_registry(self.registry)
        root_patch = patch.object(check, "ROOT", self.root)
        root_patch.start()
        self.addCleanup(root_patch.stop)

    def write(self, relative: str, text: str) -> None:
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def write_registry(self, registry: dict) -> None:
        self.write("registry/results.json", json.dumps(registry))

    def validate(self) -> str:
        output = io.StringIO()
        with redirect_stdout(output):
            check.check_inventory()
        return output.getvalue()

    def test_empty_scaffold_passes_without_traversing_dependency_cache(self) -> None:
        self.write(".lake/packages/mathlib/Mathlib/Existing.lean", "theorem dependency := True.intro\n")
        self.write(".lake/build/Temporary.lean", "axiom cache_marker : False\n")
        self.assertIn("0 registered mathematical results", self.validate())

    def test_nested_comments_and_strings_do_not_create_false_proof_findings(self) -> None:
        self.write("ELU.lean", ROOT_SOURCE + "/- sorry /- axiom -/ admit -/\n-- native_decide\n")
        self.write("examples/Smoke.lean", 'import ELU\n#check "sorry axiom native_decide"\n')
        self.assertIn("0 registered mathematical results", self.validate())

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
        self.write("ELU/Empty.lean", "module\n")
        with self.assertRaisesRegex(RuntimeError, "Root import mismatch"):
            self.validate()
        self.write("ELU.lean", ROOT_SOURCE + "public import ELU.Empty\n")
        self.assertIn("1 ELU submodules", self.validate())
        for imports in ["import ELU.Empty\n", "public import ELU.Empty\npublic import ELU.Empty\n"]:
            with self.subTest(imports=imports):
                self.write("ELU.lean", ROOT_SOURCE + imports)
                with self.assertRaisesRegex(RuntimeError, "public and appear exactly once"):
                    self.validate()

    def test_registry_and_source_must_both_remain_explicitly_empty(self) -> None:
        for registry in [
            {"schema_version": 1, "results": []},
            {"schema_version": 1, "stage": "library", "results": []},
            {"schema_version": 1, "stage": "scaffold", "results": [{"declaration": "ELU.test"}]},
        ]:
            with self.subTest(registry=registry):
                self.write_registry(registry)
                with self.assertRaises(RuntimeError):
                    self.validate()
        self.write_registry(self.registry)
        self.write("ELU.lean", ROOT_SOURCE + "namespace ELU\ndef new_value : Nat := 1\nend ELU\n")
        with self.assertRaisesRegex(RuntimeError, "Unregistered scaffold declaration"):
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


if __name__ == "__main__":
    unittest.main()
