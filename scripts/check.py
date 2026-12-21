#!/usr/bin/env python3
"""Check the registered ELU library locally and in CI.

Exact source inventories and extraction provenance complement the compiled
module/declaration audit, transitive axiom checks, examples, and kernel replay.
Native modules share the same source and compiled checks as extracted modules.
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

if __package__:
    from .catalog import check_catalog
else:
    from catalog import check_catalog


ROOT = Path(__file__).resolve().parents[1]
LEAN_VERSION = "leanprover/lean4:v4.37.0"
MATHLIB_REVISION = "b19a33db3379b26e9dd8e640ee93c4f0548fca0a"
# These released modules have a historical source and cannot be relabeled native.
EXTRACTED_MODULES = {
    f"ELU/{area}/{name}.lean"
    for area, names in (
        ("Probability", ("Convergence", "ConditionalLaw", "ConditionalApproximation",
                         "ConditionalExpectation", "ConditionalVariance", "IndependentVariance")),
        ("Algebra", ("Centering", "Residualization", "LeastSquares", "FWL", "ScoreIdentity")),
    )
    for name in names
}
# Module roots supplied by Lean and the currently pinned dependency closure.
# New dependency roots need review alongside the dependency declaration.
DEPENDENCY_MODULE_ROOTS = {
    "Init", "Lean", "Std", "Lake", "Mathlib", "Aesop", "Batteries", "Qq",
    "ProofWidgets", "Plausible", "LeanSearchClient", "ImportGraph", "Cli",
}
MODULE_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
FORBIDDEN = re.compile(r"\b(?:sorry|admit|sorryAx|axiom|native_decide|ofReduceBool)\b")
DECLARATION = re.compile(
    r"\b(?:theorem|lemma|def|abbrev|opaque|structure|inductive|class|instance|example)\b"
)


def lean_code(source: str, *, mask_strings: bool = True) -> str:
    """Mask strings and nested Lean comments while preserving line positions.

    This is a conservative source check, not a replacement for Lean's parser.
    Compilation and the compiled declaration audit remain authoritative.
    """
    masked = list(source)
    i = 0
    depth = 0
    in_string = False
    in_line_comment = False
    while i < len(source):
        if in_line_comment:
            if source[i] == "\n":
                in_line_comment = False
            else:
                masked[i] = " "
            i += 1
        elif depth:
            if source.startswith("/-", i):
                masked[i:i + 2] = "  "
                depth += 1
                i += 2
            elif source.startswith("-/", i):
                masked[i:i + 2] = "  "
                depth -= 1
                i += 2
            else:
                if source[i] != "\n":
                    masked[i] = " "
                i += 1
        elif in_string:
            if source[i] == "\\" and i + 1 < len(source):
                if mask_strings:
                    masked[i:i + 2] = "  "
                i += 2
            else:
                if source[i] == '"':
                    in_string = False
                if mask_strings and source[i] != "\n":
                    masked[i] = " "
                i += 1
        elif source.startswith("--", i):
            masked[i:i + 2] = "  "
            in_line_comment = True
            i += 2
        elif source.startswith("/-", i):
            masked[i:i + 2] = "  "
            depth = 1
            i += 2
        elif source[i] == '"':
            if mask_strings:
                masked[i] = " "
            in_string = True
            i += 1
        else:
            i += 1
    if depth or in_string:
        raise RuntimeError("Unterminated Lean comment or string in source inventory")
    return "".join(masked)


def imports_in(code: str, path: Path) -> list[tuple[bool, str]]:
    """Read one-line import commands in the project's maintained source style."""
    imports = []
    for line in code.splitlines():
        if re.match(r"\s*(?:(?:public|private)\s+)?meta\s+import\b", line):
            raise RuntimeError(f"Meta imports are unsupported in the source inventory: {path}")
        match = re.match(r"\s*(?:(public|private)\s+)?import\s+(.+?)\s*$", line)
        if not match:
            if re.match(r"\s*(?:(?:public|private)\s+)?import\b", line):
                raise RuntimeError(f"Use a complete one-line import command in {path}")
            continue
        for name in match[2].split():
            if not MODULE_NAME.fullmatch(name):
                raise RuntimeError(f"Unsupported import syntax in {path}: {line.strip()}")
            imports.append((match[1] == "public", name))
    return imports


def check_pins() -> None:
    """Check the Lean, Mathlib and package version pins."""
    if (ROOT / "lean-toolchain").read_text().strip() != LEAN_VERSION:
        raise RuntimeError("Lean pin changed; review the toolchain migration separately")

    def quoted_field(section: str, field: str) -> str:
        """Read the package's simple quoted fields without a Python dependency.

        Lake validates the full TOML syntax during the build. A different TOML
        representation needs an explicit update to this narrow pin check.
        """
        matches = re.findall(
            rf'^\s*{re.escape(field)}\s*=\s*"([^"\n]+)"\s*(?:#.*)?$',
            section, flags=re.MULTILINE,
        )
        if len(matches) != 1:
            raise RuntimeError(f"Expected one quoted {field} field in the Lake config")
        return matches[0]

    configuration = (ROOT / "lakefile.toml").read_text()
    package_section = re.split(r"^\s*\[", configuration, maxsplit=1, flags=re.MULTILINE)[0]
    if quoted_field(package_section, "name") != "ELU":
        raise RuntimeError("Expected the ELU package")
    version = quoted_field(package_section, "version")
    if not re.fullmatch(r"(?:0|[1-9][0-9]*)(?:[.](?:0|[1-9][0-9]*)){2}", version):
        raise RuntimeError("Expected a numeric major.minor.patch package version")
    registry = json.loads((ROOT / "registry/results.json").read_text())
    if registry.get("package_version") != version:
        raise RuntimeError("Registry package version differs from lakefile.toml")
    requirements = re.findall(
        r"^\s*\[\[require\]\]\s*\n(.*?)(?=^\s*\[|\Z)",
        configuration, flags=re.MULTILINE | re.DOTALL,
    )
    if len(requirements) != 1 or quoted_field(requirements[0], "name") != "mathlib":
        raise RuntimeError("The package must have exactly the reviewed mathlib dependency")
    if quoted_field(requirements[0], "rev") != MATHLIB_REVISION:
        raise RuntimeError("mathlib declaration differs from the reviewed exact revision")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    packages = manifest.get("packages", [])
    if manifest.get("name") != "ELU" or not isinstance(packages, list):
        raise RuntimeError("Invalid ELU Lake manifest")
    names = [package.get("name") for package in packages]
    if len(names) != len(set(names)):
        raise RuntimeError("Duplicate package names in the Lake manifest")
    for package in packages:
        if package.get("type") != "git" or not re.fullmatch(
            r"[0-9a-f]{40}", package.get("rev", "")
        ):
            raise RuntimeError("Every dependency must resolve to an exact Git commit")
    mathlib = [package for package in packages if package.get("name") == "mathlib"]
    if len(mathlib) != 1 or mathlib[0].get("rev") != MATHLIB_REVISION:
        raise RuntimeError("mathlib manifest revision differs from the dependency declaration")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check_literature(registry: dict) -> None:
    """Check ownership and status of cited results, separately from code provenance."""
    modules = {m["lean_file"]: m for m in registry["modules"]}
    owned = set()
    for result in registry["results"]:
        files = result["lean_files"]
        paths = [p for p in files if p.startswith("ELU/Literature/")]
        if not paths and "literature" not in result:
            continue
        key = result["id"]
        entry = result.get("literature")
        if not isinstance(entry, dict) or not re.fullmatch(r"L[1-9]\d*", key):
            raise RuntimeError(f"{key}: use an L-number and literature metadata")
        if not paths or len(paths) != len(files) or len(set(paths)) != len(paths) or owned.intersection(paths):
            raise RuntimeError(f"{key}: literature modules need a single dedicated result card")
        owned.update(paths)
        folder = Path(paths[0]).parent
        statement = str(folder / "Statement.lean")
        if (folder.parent != Path("ELU/Literature") or statement not in paths
                or any(Path(p).parent != folder for p in paths)):
            raise RuntimeError(f"{key}: expected one Literature/<Key>/ folder with Statement.lean")
        for field in ("source", "url", "locator", "specialization", "target", "example"):
            if not isinstance(entry.get(field), str) or not entry[field].strip():
                raise RuntimeError(f"{key}: missing literature field {field}")
        if not re.fullmatch(r"https://\S+", entry["url"]):
            raise RuntimeError(f"{key}: provide a stable HTTPS source URL")
        if entry["target"] not in modules[statement]["definitions"]:
            raise RuntimeError(f"{key}: target must be defined in {statement}")
        example = Path(entry["example"])
        if (example.parent != Path("examples") or example.suffix != ".lean"
                or not (ROOT / example).is_file()):
            raise RuntimeError(f"{key}: supply a maintained Lean example")
        prefix = ".".join(folder.parts) + "."
        imports = imports_in(lean_code((ROOT / example).read_text()), example)
        if not any(name.startswith(prefix) for _, name in imports):
            raise RuntimeError(f"{key}: example must import the literature family")
        if entry.get("review") not in ("pending", "agent_reviewed", "human_reviewed"):
            raise RuntimeError(f"{key}: record review separately from proof status")
        status = entry.get("proof_status")
        if status not in ("not_started", "in_progress", "conditional", "closed") or "proof_endpoint" not in entry:
            raise RuntimeError(f"{key}: record proof status and endpoint")
        endpoint = entry["proof_endpoint"]
        if status == "closed":
            if not any(endpoint in modules[p]["declarations"] for p in paths):
                raise RuntimeError(f"{key}: closed requires a theorem in this family")
        elif endpoint is not None:
            raise RuntimeError(f"{key}: leave the endpoint null until the proof is closed")


def code_digest(source: str) -> str:
    """Compare released code independently of documentation and blank lines."""
    lines = lean_code(source, mask_strings=False).splitlines()
    return sha256_bytes("\n".join(line.rstrip() for line in lines if line.strip()).encode())


def check_registered_modules(registry: dict, library_files: list[Path], codes: dict) -> tuple[int, int]:
    """Match authored declarations, exact source bytes, and extraction provenance.

    This source inventory covers theorems, definitions, abbreviations and structures.
    Each file has one ELU namespace, possibly qualified. The compiled audit
    checks the full registered names and the originating module.
    A new declaration style must extend both this inventory and the compiled
    audit. Generated declarations are covered separately by the compiled audit.
    Historical modules refer to the first ELU release containing them. Reviewed
    fingerprints allow offline checks without prior Git objects or other repositories.
    """
    records = registry.get("modules")
    if not isinstance(records, list) or not records:
        raise RuntimeError("Library registry requires nonempty module records")
    paths = [record.get("lean_file") for record in records]
    expected = {str(path.relative_to(ROOT)) for path in library_files}
    if len(set(paths)) != len(paths) or set(paths) != expected:
        raise RuntimeError("Registry module coverage differs from maintained ELU modules")
    all_names = []
    theorem_count = definition_count = 0
    for record in records:
        relative = record["lean_file"]
        path = ROOT / relative
        data = path.read_bytes()
        if record.get("source_sha256") != sha256_bytes(data):
            raise RuntimeError(f"Source hash mismatch for {relative}")
        code = codes[path]
        found = list(re.finditer(
            r"^(?:noncomputable\s+)?(theorem|def|abbrev|structure)\s+"
            r"([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)(?=\s|[:({\[])",
            code, flags=re.MULTILINE,
        ))
        if len(found) != len(list(DECLARATION.finditer(code))):
            raise RuntimeError(f"Unsupported or unregistered declaration syntax in {relative}")
        namespaces = re.findall(r"^namespace\s+(\S+)\s*$", code, flags=re.MULTILINE)
        if (len(namespaces) != 1 or not MODULE_NAME.fullmatch(namespaces[0])
                or namespaces[0].split(".")[0] != "ELU"):
            raise RuntimeError(f"Expected one ELU namespace in {relative}")
        prefix = namespaces[0] + "."
        declarations = [prefix + match[2] for match in found if match[1] == "theorem"]
        definitions = [prefix + match[2] for match in found if match[1] != "theorem"]
        if record.get("declarations") != declarations or record.get("definitions") != definitions:
            raise RuntimeError(f"Authored declaration inventory mismatch for {relative}")
        all_names.extend(declarations + definitions)
        theorem_count += len(declarations)
        definition_count += len(definitions)
        provenance = record.get("source_provenance", {})
        if provenance == {"kind": "native"}:
            if relative in EXTRACTED_MODULES:
                raise RuntimeError(f"Historical extraction cannot be relabeled native: {relative}")
            continue
        if (not isinstance(provenance, dict)
                or set(provenance) != {"kind", "commit", "lean_file", "source_sha256", "code_sha256"}
                or provenance.get("kind") != "released"
                or provenance.get("lean_file") != relative
                or not isinstance(provenance.get("commit"), str)
                or not re.fullmatch(r"[0-9a-f]{40}", provenance["commit"])
                or provenance["commit"] == "0" * 40
                or not isinstance(provenance.get("source_sha256"), str)
                or not re.fullmatch(r"[0-9a-f]{64}", provenance["source_sha256"])):
            raise RuntimeError(f"Unreviewed extraction provenance for {relative}")
        if provenance["code_sha256"] != code_digest(data.decode()):
            raise RuntimeError(f"Code differs from the released baseline in {relative}")
    if len(set(all_names)) != len(all_names):
        raise RuntimeError("Duplicate authored declaration across registry modules")
    if (registry.get("authored_theorem_count") != theorem_count
            or registry.get("definition_count") != definition_count):
        raise RuntimeError("Registry authored declaration counts do not match the source inventory")
    results = registry.get("results")
    if not isinstance(results, list) or not results:
        raise RuntimeError("Library registry requires a nonempty result-card inventory")
    covered = set()
    ids = []
    for result in results:
        ids.append(result.get("id"))
        listed = result.get("lean_files")
        if not isinstance(listed, list) or not listed or not set(listed) <= expected:
            raise RuntimeError("Result card module coverage is invalid")
        covered.update(listed)
        card = Path(result.get("result_card", ""))
        if (card.is_absolute() or ".." in card.parts or card.suffix != ".md"
                or not (ROOT / card).is_file()):
            raise RuntimeError("Result card path must identify a maintained Markdown file")
    if covered != expected or None in ids or len(set(ids)) != len(ids):
        raise RuntimeError("Result cards must uniquely identify and cover all maintained modules")
    check_literature(registry)
    return theorem_count, definition_count


def check_inventory() -> None:
    """Validate the complete local source boundary and registered library."""
    registry = json.loads((ROOT / "registry/results.json").read_text())
    if registry.get("schema_version") != 2 or registry.get("stage") != "library":
        raise RuntimeError("Expected registry schema 2 with stage 'library'")
    root_file = ROOT / "ELU.lean"
    local_files = []
    for directory, subdirectories, filenames in os.walk(ROOT):
        # Do not traverse dependency sources, build products, or Git internals.
        subdirectories[:] = [name for name in subdirectories if name not in {".lake", ".git"}]
        for filename in filenames:
            if not filename.endswith(".lean"):
                continue
            path = Path(directory) / filename
            relative = path.relative_to(ROOT)
            allowed = relative == Path("ELU.lean") or (
                len(relative.parts) > 1 and relative.parts[0] in {"ELU", "scripts", "examples"}
            )
            if not allowed:
                raise RuntimeError(f"Lean source outside maintained locations: {relative}")
            local_files.append(path)
    if root_file not in local_files or ROOT / "scripts/Audit.lean" not in local_files:
        raise RuntimeError("The library requires ELU.lean and scripts/Audit.lean")
    library_files = sorted(path for path in local_files if path.relative_to(ROOT).parts[0] == "ELU")
    modules = {
        ".".join(path.relative_to(ROOT).with_suffix("").parts)
        for path in library_files
    }
    source_files = [root_file, *library_files]
    example_files = sorted(
        path for path in local_files if path.relative_to(ROOT).parts[0] == "examples"
    )
    if not example_files:
        raise RuntimeError("The library needs compiled usage examples")
    local_modules = {
        ".".join(path.relative_to(ROOT).with_suffix("").parts): path
        for path in local_files
    }
    library_modules = {"ELU", *modules}
    codes = {}
    for path in sorted(local_files):
        code = lean_code(path.read_text())
        codes[path] = code
        forbidden = FORBIDDEN.search(code)
        if forbidden:
            line = code.count("\n", 0, forbidden.start()) + 1
            raise RuntimeError(f"Forbidden proof construct in {path.relative_to(ROOT)}:{line}")
        for _, name in imports_in(code, path.relative_to(ROOT)):
            if "Scratch" in name.split("."):
                raise RuntimeError(f"Scratch import in {path.relative_to(ROOT)}")
            if name.startswith("ELU.") and name not in modules:
                raise RuntimeError(f"Missing local module {name} imported by {path.relative_to(ROOT)}")
            if name in local_modules:
                if path in source_files and name not in library_modules:
                    raise RuntimeError(
                        f"Library import outside audited ELU modules in {path.relative_to(ROOT)}: {name}"
                    )
            elif name.split(".")[0] not in DEPENDENCY_MODULE_ROOTS:
                raise RuntimeError(f"Import outside maintained modules or pinned dependencies: {name}")
    root_imports = [
        (public, name) for public, name in imports_in(codes[root_file], Path("ELU.lean"))
        if name.startswith("ELU.")
    ]
    names = [name for _, name in root_imports]
    if len(names) != len(set(names)) or any(not public for public, _ in root_imports):
        raise RuntimeError("Every root ELU import must be public and appear exactly once")
    if set(names) != modules:
        raise RuntimeError(
            f"Root import mismatch; missing={sorted(modules-set(names))}, "
            f"extra={sorted(set(names)-modules)}"
        )
    if DECLARATION.search(codes[root_file]):
        raise RuntimeError("The public root must contain imports, not authored mathematical declarations")
    theorem_count, definition_count = check_registered_modules(registry, library_files, codes)
    print(
        f"PASS: inventory covers the root and {len(modules)} ELU submodules; "
        f"{theorem_count} authored theorems and {definition_count} definitions/structures.",
        flush=True,
    )


def run(*args: str, reject_lean_warnings: bool = False) -> None:
    print("+ " + " ".join(args), flush=True)
    environment = os.environ.copy()
    environment.setdefault("LEAN_NUM_THREADS", "1")
    if not reject_lean_warnings:
        subprocess.run(args, cwd=ROOT, env=environment, check=True)
        return
    completed = subprocess.run(
        args, cwd=ROOT, env=environment, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    print(completed.stdout, end="", flush=True)
    completed.check_returncode()
    for line in completed.stdout.splitlines():
        try:
            diagnostic = json.loads(line)
        except ValueError:
            continue
        if isinstance(diagnostic, dict) and diagnostic.get("severity") in {"warning", "error"}:
            raise RuntimeError("Lean emitted a warning or error diagnostic during direct compilation")


def check_replay_modules(root: Path) -> None:
    """Check exactly the local module prefix that LeanChecker will enumerate."""
    expected = {p.relative_to(root).with_suffix(".olean") for p in (root / "ELU").rglob("*.lean")}
    cache = root / ".lake/build/lib/lean"
    actual = {p.relative_to(cache) for p in (cache / "ELU").rglob("*.olean")}
    if expected != actual or not (cache / "ELU.olean").is_file():
        raise RuntimeError("ELU build products differ from source modules. "
                           "Use `lake clean ELU` and rebuild before replay.")


def inventory() -> None:
    check_pins()
    check_inventory()
    check_catalog(ROOT)
    print("PASS: inventory only. Lean compilation and proof auditing were not run.")


def acceptance(*, integration: bool) -> None:
    # ELU has no paper dependency or historical adapter replay to skip.
    run(sys.executable, "-m", "unittest", "discover", "-s", "tests")
    check_pins()
    check_inventory()
    check_catalog(ROOT)
    lake = shutil.which("lake")
    if lake is None:
        fallback = Path.home() / ".elan/bin/lake"
        if not fallback.is_file():
            raise RuntimeError("Install elan and the pinned Lean toolchain before verification")
        lake = str(fallback)
    run(lake, "build", "--wfail")
    check_replay_modules(ROOT)
    for diagnostic in sorted((ROOT / "scripts").rglob("*.lean")):
        run(lake, "env", "lean", "--json", "-DwarningAsError=true",
            str(diagnostic.relative_to(ROOT)), reject_lean_warnings=True)
    for example in sorted((ROOT / "examples").rglob("*.lean")):
        run(lake, "env", "lean", "--json", "-DwarningAsError=true",
            str(example.relative_to(ROOT)), reject_lean_warnings=True)
    run(lake, "env", "leanchecker", "ELU")
    print("PASS: ELU library checks completed for the registered authored declarations.", flush=True)
    print(
        "Examples check the registered interfaces. Kernel replay checks ELU "
        "relative to pinned imports; it is not a replay of all mathlib or an independent kernel.",
        flush=True,
    )


if __name__ == "__main__":
    from workflow import cli
    cli(ROOT, "ELU", run, acceptance, inventory)
