# Verification guide

Run `python3 scripts/check.py` from the repository root. GitHub Actions uses the same command. For source and registry checks without Lean compilation, use `python3 scripts/check.py --inventory-only`.

## Coverage

The library registry records every maintained module, its source hash, all authored mathematical declarations, and its original source provenance. The root must import every maintained module exactly once. The validator checks the complete source inventory and the approved namespace-and-internal-import transformation from each module’s recorded Bilinear baseline. Missing or extra files, declarations, and mappings are errors.

The compiled audit loads theorem bodies through legacy imports and checks every ELU-origin declaration, including generated declarations. Public registry endpoints must exist in the expected defining module and have the recorded kind. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted in transitive axiom closures. Source scans are supplementary.

All maintained examples compile. Direct compiler calls inspect JSON diagnostic severity as well as the exit code. This matters because the pinned compiler can return success for a deprecated-import warning even with `warningAsError`. Lake builds also reject warnings.

The bundled `lake env leanchecker ELU` replays project declarations through Lean's own kernel relative to pinned imports. It does not provide an independently implemented kernel or replay all Mathlib.

## Reuse in a paper

The paper pins a full ELU commit and records its own model correspondence. An extracted theorem remains the same mathematical result under its new ownership. Bilinear retains original proof bytes, historical ledgers and reports, and compatibility declarations. Its migration audit compares the elaborated historical statements with the imported interfaces.

A paper's compiled transitive audit checks its use of ELU. ELU also receives a complete independent audit, examples, and kernel replay at the pinned commit. Reusing the same verified dependency cache saves disk space without changing source revisions. Record that cache use in the acceptance evidence.

## Evidence and limits

The probability result card records the exact scope and examples. Verification records identify actual checked revisions and commands. Historical [setup evidence](verification/SETUP.md) describes the earlier empty scaffold and remains historical. Both migrations have their own verification records. Bilinear’s current migration catalog preserves the earlier record and resolves its historical evidence through the appropriate immutable archives.

Successful compilation proves the encoded statement. Mathematical correspondence and useful assumptions require separate review. The migrated Gaussian predicate is a target definition, and the random-scale result requires its lower bound a.e. at every sample size. No martingale approximation theorem, conditional transfer theorem, or paper CLT is established by this migration.
