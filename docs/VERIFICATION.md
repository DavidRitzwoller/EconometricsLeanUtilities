# Verification guide

From the repository root, select the smallest check that answers the task.

| Command | What passes |
|---|---|
| `python3 scripts/check.py dev ELU.Algebra.LeastSquares examples/LeastSquares.lean` | The requested modules and examples, including their required imports |
| `python3 scripts/check.py --inventory-only` | Source, registry and dependency pins only |
| `python3 scripts/check.py integration` | All ELU checks on the candidate. This is the PR gate |
| `python3 scripts/check.py release` | Full acceptance in a clean checkout plus an ignored local report at `.lake/verification-<commit>.txt` |
| `python3 scripts/check.py` | Original complete acceptance without generating a report |

Use actual module names or paths and explicitly name relevant examples during development. An example importing the root can build the whole library. Development can use local Lake overrides. Remove them for integration and release. CI runs on PRs into main and manual dispatch only. Manual release checks print the transcript and report header to the job log. No mode tags or publishes anything.

## New and extracted modules

For an original proof, create a new module with the same declaration inventory, current source hash, root import, result card and meaningful example as any other maintained module. Set its registry field to `"source_provenance": {"kind": "native"}`. Cite any mathematical source in the result card. A future extraction from a different project needs a reviewed extraction format. Never label a copied module native.

## Coverage

The library registry records every maintained module, its source hash, all authored mathematical declarations, and its original source provenance. The root must import every maintained module exactly once. The validator checks the complete source inventory and the approved namespace-and-internal-import transformation for each extracted module against its recorded Bilinear baseline. Missing or extra files, declarations, and mappings are errors.

The compiled audit loads theorem bodies through legacy imports and checks every ELU-origin declaration, including generated declarations. Public registry endpoints must exist in the expected defining module and have the recorded kind. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted in transitive axiom closures. Source scans are supplementary.

All maintained examples compile. Direct compiler calls inspect JSON diagnostic severity as well as the exit code. This matters because the pinned compiler can return success for a deprecated-import warning even with `warningAsError`. Lake builds also reject warnings.

The bundled `lake env leanchecker ELU` replays project declarations through Lean's own kernel relative to pinned imports. It does not provide an independently implemented kernel or replay all Mathlib.

## Reuse in a paper

The paper pins a full ELU commit and records its own model correspondence. An extracted theorem remains the same mathematical result under its new ownership. Bilinear retains original proof bytes, historical ledgers and reports, and compatibility declarations. Its migration audit compares the elaborated historical statements with the imported interfaces.

A paper's compiled transitive audit checks its use of ELU. Bilinear can reuse prior acceptance for a matching verified ELU pin during integration. Its complete acceptance and release paths always run ELU's audit, examples and replay. Reusing the same verified dependency cache saves disk space without changing source revisions. Record that cache use in the acceptance evidence.

## Evidence and limits

The probability result card records the exact scope and examples. Verification records identify actual checked revisions and commands. Historical [setup evidence](verification/SETUP.md) describes the earlier empty scaffold and remains historical. Both migrations have their own verification records. Bilinear’s current migration catalog preserves the earlier record and resolves its historical evidence through the appropriate immutable archives.

Successful compilation proves the encoded statement. Mathematical correspondence and useful assumptions require separate review. The migrated Gaussian predicate is a target definition, and the random-scale result requires its lower bound a.e. at every sample size. No martingale approximation theorem, conditional transfer theorem, or paper CLT is established by this migration.
