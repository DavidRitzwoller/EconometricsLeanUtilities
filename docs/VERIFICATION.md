# Verification guide

## Foundation scope

Run `python3 scripts/check.py` from the repository root. This is also the GitHub Actions acceptance command. The initial library is a scaffold with zero ELU mathematical declarations. Its smoke example applies an existing Mathlib theorem. Passing this suite establishes the package setup and does not certify a result from Bilinear or a new probability theorem.

Run `python3 scripts/check.py --inventory-only` for the scaffold's source, configuration, and registry inventory without Lean compilation. Documentation changes can use this narrower check when proof sources and verification code are unchanged.

## Acceptance components

Ten Python regression tests cover inventory failures, including local imports outside maintained module paths. The inventory checks the explicit scaffold state, pinned package configuration and manifest, complete public root imports, and maintained Lean source. Source scans diagnose forbidden proof placeholders, axiom declarations, and exploratory imports. Lake then builds with warnings rejected.

The compiled audit loads ELU through legacy imports so theorem bodies are visible. It inspects declarations originating in ELU modules or its namespace and computes their transitive axiom dependencies. The allowlist is `propext`, `Classical.choice`, and `Quot.sound`. Zero declarations are reported as the current empty scaffold. An empty source scan cannot replace this compiled audit.

Each file under examples is compiled with warnings rejected. Direct compiler calls inspect JSON diagnostic severity as well as the exit code, since the pinned compiler can return success for an import warning despite `warningAsError`. Finally `lake env leanchecker ELU` replays project declarations relative to the pinned imported environment using Lean's own kernel. It provides neither an independent kernel implementation nor a full replay of Mathlib.

## First mathematical admission

The scaffold registry is intentionally empty. Before admitting the first mathematical module, extend the inventory schema and compiled audit policy to validate actual module ownership, declarations, source hashes, result status, and examples. Require nonempty mathematical coverage at that stage. Add meaningful validator regressions for the new provenance rules. Keep all maintained modules visible in the public root and acceptance command.

When extracting Bilinear material, introduce a migration provenance record before replacing any protected files. Run ELU's audit over all its declarations and Bilinear's audit over its transitive proof dependencies. Replay each package. Retain the original mathematical correspondence reviews and record the extraction as a new checked event.

## Reproduction evidence

Record actual commands, versions, source revision, results, and cache use. A fresh CI checkout retrieves the pinned dependencies and their cache. Local setup may reuse the identical pinned Bilinear dependency cache. Configuration success and cache retrieval are separate from checking the intended mathematical statement.

For mathematical releases, follow VERSIONING.md and include affected downstream commits. Claim human review only when a human actually performed it. Proposed generated documentation, additional checkers, and downstream private-dependency integration remain planned until implemented and tested.
