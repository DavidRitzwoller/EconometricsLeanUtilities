# ELU — Econometrics Lean Utilities

A private Lean library for reusable econometric mathematics and substantial probability results used in research papers.

**Current state.** This repository contains the package foundation, verification tools, and development standards. It contains no ELU mathematical results yet. The smoke example checks that the pinned Lean and Mathlib environment can be used. The Bilinear extraction is planned on `codex/bilinear-revision`.

## Start here

| Your task | Guide |
|---|---|
| Understand the package and its boundaries | [Architecture](docs/ARCHITECTURE.md) |
| Work on ELU and a paper together | [Development workflow](docs/WORKFLOW.md) |
| Begin another formalization project | [Formal workspace guide](docs/FORMAL_WORKSPACE.md) |
| Contribute a result | [Contribution guide](CONTRIBUTING.md) and [result template](templates/result-card.md) |
| Review a mathematical proof | [Standards](STANDARDS.md) |
| Understand versions and dependencies | [Versioning](VERSIONING.md) |
| Find planned work | [Roadmap](ROADMAP.md) and [Bilinear migration plan](docs/MIGRATION.md) |
| Reproduce the foundation checks | [Verification](docs/VERIFICATION.md) and [setup record](docs/verification/SETUP.md) |

## Reproduce the environment

Install Git, Python 3.8 or later, and [elan](https://github.com/leanprover/elan). Authenticate with GitHub using an account that has access to this private repository. Then run the following commands from its parent directory.

```sh
git clone git@github.com:DavidRitzwoller/EconometricsLeanUtilities.git
cd EconometricsLeanUtilities
lake exe cache get
python3 scripts/check.py
```

The package pins Lean `4.37.0` and Mathlib commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, matching the Bilinear baseline. Keep `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` together. Reproduction uses the committed manifest. Dependency updates are separate reviewed changes.

The acceptance command runs validator regressions, validates the scaffold inventory, builds with warnings rejected, audits ELU declarations for transitive axioms, compiles examples, and runs the bundled Lean kernel replay. The empty scaffold is reported explicitly. Future admission of mathematical modules must add their result inventory and extend the scaffold validator.

## Organization

`ELU.lean` is the public entry point. Future subject modules belong under `ELU/`. `docs/` explains design and verification, `templates/` supplies review forms, `registry/` records result status, and `examples/` contains compiled applications. Directories are added when their first maintained module is introduced.

ELU supplies reusable results. Paper repositories supply their models, manuscript snapshots, theorem correspondence, and applications. The dependency direction is Mathlib → ELU → paper. ELU must build without access to a paper repository.

## Ownership and visibility

Owner and initial maintainer is David Ritzwoller. The repository is private. Existing ownership conventions are retained and no open-source license is selected by this setup. See [rights and attribution](RIGHTS.md). Public release, access grants, and upstream submissions require the owner's instruction.

Package version `0.1.0-dev` denotes development. No mathematical release has been tagged.
