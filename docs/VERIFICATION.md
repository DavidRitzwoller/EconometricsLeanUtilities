# Verification

Run commands from the repository root with Python 3 and [elan](https://github.com/leanprover/elan). Lake uses the committed Lean and Mathlib pins.

| Scope | Command |
|---|---|
| Selected proof and example | `python3 scripts/check.py dev ELU.Algebra.FWL examples/FWL.lean` |
| Catalog, public names and documentation links | `python3 scripts/catalog.py` |
| Pins, sources and registry | `python3 scripts/check.py --inventory-only` |
| Pull request | `python3 scripts/check.py integration` |
| Clean release checkout | `python3 scripts/check.py release` |

Integration runs the validator tests, checks the inventory, builds with warnings rejected, audits declarations and transitive axioms, compiles examples and replays ELU through Lean’s bundled kernel. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. This checks the formal statements. Mathematical correspondence requires separate review.

The registry records the hash of every source file. For extracted modules, it also records the source path, source hash, and a fingerprint of the Lean code. The checker computes the fingerprint locally, ignoring comments and blank lines. It needs no other repository.

The [catalog check](../scripts/catalog.py) also runs during inventory and integration. It links each guide to the registry, verifies that each entry belongs to its family, checks the examples and checks the protected import paths and names. Use [the layout guide](ARCHITECTURE.md) when updating the tables. Comparing types and compiling downstream proofs provide additional compatibility evidence.

After moving a module, start integration with a fresh build of the package. LeanChecker enumerates every compiled module with the package prefix, including obsolete paths. In a checkout containing old generated output, `lake clean ELU` clears only this package's build products. Rebuild before replay.

Release verification writes `.lake/verification-<commit>.txt` locally. No check publishes a release.
