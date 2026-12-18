#!/usr/bin/env python3
"""Check the explicitly empty ELU scaffold locally and in CI.

The first mathematical module needs a reviewed result schema and a nonempty
declaration audit. Until then, an empty registry must not conceal project
mathematics. Source scanning is supplementary to compilation and the axiom audit.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
LEAN_VERSION = "leanprover/lean4:v4.37.0"
MATHLIB_REVISION = "b19a33db3379b26e9dd8e640ee93c4f0548fca0a"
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


def lean_code(source: str) -> str:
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
                masked[i] = " "
                if source[i + 1] != "\n":
                    masked[i + 1] = " "
                i += 2
            else:
                if source[i] == '"':
                    in_string = False
                if source[i] != "\n":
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
            raise RuntimeError(f"Meta imports are unsupported in the scaffold inventory: {path}")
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
    """Keep the initial environment aligned with the verified Bilinear baseline."""
    if (ROOT / "lean-toolchain").read_text().strip() != LEAN_VERSION:
        raise RuntimeError("Lean pin changed; review the toolchain migration separately")

    def quoted_field(section: str, field: str) -> str:
        """Read the scaffold's simple quoted fields without a Python dependency.

        Lake validates the full TOML syntax during the build. A different TOML
        representation needs an explicit update to this narrow pin check.
        """
        matches = re.findall(
            rf'^\s*{re.escape(field)}\s*=\s*"([^"\n]+)"\s*(?:#.*)?$',
            section, flags=re.MULTILINE,
        )
        if len(matches) != 1:
            raise RuntimeError(f"Expected one quoted {field} field in the scaffold Lake config")
        return matches[0]

    configuration = (ROOT / "lakefile.toml").read_text()
    package_section = re.split(r"^\s*\[", configuration, maxsplit=1, flags=re.MULTILINE)[0]
    if (quoted_field(package_section, "name") != "ELU"
            or quoted_field(package_section, "version") != "0.1.0-dev"):
        raise RuntimeError("Expected the ELU 0.1.0-dev scaffold package")
    requirements = re.findall(
        r"^\s*\[\[require\]\]\s*\n(.*?)(?=^\s*\[|\Z)",
        configuration, flags=re.MULTILINE | re.DOTALL,
    )
    if len(requirements) != 1 or quoted_field(requirements[0], "name") != "mathlib":
        raise RuntimeError("The scaffold must have exactly the reviewed mathlib dependency")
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
            raise RuntimeError("Every scaffold dependency must resolve to an exact Git commit")
    mathlib = [package for package in packages if package.get("name") == "mathlib"]
    if len(mathlib) != 1 or mathlib[0].get("rev") != MATHLIB_REVISION:
        raise RuntimeError("mathlib manifest revision differs from the dependency declaration")


def check_inventory() -> None:
    """Validate the empty stage and complete local import coverage.

    A nonempty mathematical library must extend the registry and compiled audit
    together. Do not merely remove this guard or exclude a module from imports.
    """
    registry = json.loads((ROOT / "registry/results.json").read_text())
    if registry.get("schema_version") != 1 or registry.get("stage") != "scaffold":
        raise RuntimeError("Expected registry schema 1 with explicit stage 'scaffold'")
    if registry.get("results") != []:
        raise RuntimeError(
            "The scaffold registry must be empty; define and validate the result schema "
            "before admitting mathematical results"
        )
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
        raise RuntimeError("The scaffold requires ELU.lean and scripts/Audit.lean")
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
        raise RuntimeError("The scaffold needs a compiled environment smoke example")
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
    for path in source_files:
        if DECLARATION.search(codes[path]):
            raise RuntimeError(
                f"Unregistered scaffold declaration in {path.relative_to(ROOT)}; "
                "add the reviewed result schema and nonempty compiled audit together"
            )
    print(
        f"PASS: scaffold inventory covers the root and {len(modules)} ELU submodules; "
        "0 registered mathematical results.",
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


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--inventory-only", action="store_true",
        help="check source, imports, registry, and dependency pins without compiling Lean",
    )
    arguments = parser.parse_args()
    if not arguments.inventory_only:
        run(sys.executable, "-m", "unittest", "discover", "-s", "tests")
    check_pins()
    check_inventory()
    if arguments.inventory_only:
        print("PASS: inventory checks only; Lean compilation and proof auditing were not run.")
        return
    lake = shutil.which("lake")
    if lake is None:
        fallback = Path.home() / ".elan/bin/lake"
        if not fallback.is_file():
            raise RuntimeError("Install elan and the pinned Lean toolchain before verification")
        lake = str(fallback)
    run(lake, "build", "--wfail")
    for diagnostic in sorted((ROOT / "scripts").rglob("*.lean")):
        run(lake, "env", "lean", "--json", "-DwarningAsError=true",
            str(diagnostic.relative_to(ROOT)), reject_lean_warnings=True)
    for example in sorted((ROOT / "examples").rglob("*.lean")):
        run(lake, "env", "lean", "--json", "-DwarningAsError=true",
            str(example.relative_to(ROOT)), reject_lean_warnings=True)
    run(lake, "env", "leanchecker", "ELU")
    print("PASS: ELU scaffold checks completed; 0 ELU mathematical results are claimed.", flush=True)
    print(
        "The smoke example checks the environment using mathlib. Kernel replay checks ELU "
        "relative to pinned imports; it is not a replay of all mathlib or an independent kernel.",
        flush=True,
    )


if __name__ == "__main__":
    main()
