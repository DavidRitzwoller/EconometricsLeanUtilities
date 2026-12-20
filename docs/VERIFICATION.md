# Verification

Run commands from the repository root with Python 3 and [elan](https://github.com/leanprover/elan). Lake uses the committed Lean and Mathlib pins.

| Scope | Command |
|---|---|
| Selected proof and example | `python3 scripts/check.py dev ELU.Algebra.FWL examples/FWL.lean` |
| Pins, sources and registry | `python3 scripts/check.py --inventory-only` |
| Pull request | `python3 scripts/check.py integration` |
| Clean release checkout | `python3 scripts/check.py release` |

Integration runs the validator tests, checks the inventory, builds with warnings rejected, audits declarations and transitive axioms, compiles examples and replays ELU through Lean’s bundled kernel. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. This checks the formal statements. Mathematical correspondence requires separate review.

The registry records exact current file hashes. Historical modules also identify the ELU release commit, original file hash and code fingerprint. The offline check compares code after masking comments and skipping blank lines. It needs no other repository. Original records remain in immutable tags.

Release verification writes `.lake/verification-<commit>.txt` locally. No check publishes a release.
