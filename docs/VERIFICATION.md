# Verification

Run commands from the repository root with Python 3 and [elan](https://github.com/leanprover/elan). Lake uses the committed Lean and Mathlib pins. During development, choose the smallest check that covers the change.

| Scope | Command |
|---|---|
| Selected proof and example | `python3 scripts/check.py dev ELU.Algebra.FWL examples/FWL.lean` |
| Catalog, public names and documentation links | `python3 scripts/catalog.py` |
| Pins, sources, registry and the catalog above | `python3 scripts/check.py --inventory-only` |
| Checker changes | `python3 -m unittest discover -s tests` |
| Pull request into `main` and each push to `main` | CI runs `python3 scripts/check.py integration` |
| Clean release checkout | `python3 scripts/check.py release` |

For prose and links, the catalog check suffices. For module moves, check the inventory and build the affected modules, imports and examples. When editing a checker, exercise the changed behavior on a small target. Reuse current results at development checkpoints. Plain `python3 scripts/check.py` runs full acceptance.

## Integration

Integration runs the validator tests, checks the inventory, builds with warnings rejected, audits declarations and transitive axioms, compiles examples and replays ELU through Lean’s bundled kernel. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. This checks the formal statements. Mathematical correspondence requires separate review.

The registry records the hash of every source file. For extracted modules, it also records the source path, source hash, and a fingerprint of the Lean code. The checker computes the fingerprint locally, ignoring comments and blank lines. It needs no other repository.

The [catalog check](../scripts/catalog.py) also runs during inventory and integration. It links each guide to the registry, verifies that each entry belongs to its family, checks the examples and checks the protected import paths and names. Use [the layout guide](ARCHITECTURE.md) when updating the tables. Comparing types and compiling downstream proofs provide additional compatibility evidence.

Integration rejects obsolete compiled module paths before building and checks the complete module list after building. If stale files remain after a move, `lake clean ELU` clears just this package's build products. Rebuild the affected targets. The [replay runner](../scripts/replay.py) stops LeanChecker after an explicit failure and returns a failed check. For diagnosis, replay the affected module with a command such as `lake env leanchecker ELU.Algebra.FWL`. A focused retry leaves full acceptance pending.

Follow the [workflow](WORKFLOW.md) for the PR and post-merge runs. Release verification writes `.lake/verification-<commit>.txt` for the exact clean commit. Retain the report as [release evidence](../VERSIONING.md). No check publishes a release.
