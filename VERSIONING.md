# Versions and compatibility

The current release is **v0.2.0**. Keep it and v0.1.0 immutable. Routine development and accepted integrations accumulate without changing the package version. Use the exact commit to identify the source between releases.

| Decision | Example | When |
|---|---|---|
| Development checkpoint or merge | Unchanged | Normal work including compatible new proofs |
| Patch release | 0.2.1 | Intentional collection of compatible improvements or repairs |
| Minor release | 0.3.0 | Substantial new capability or significant interface change |
| Stable release | 1.0.0 | Explicit decision on sustained API stability |

These examples describe our pre-1.0 policy. No milestone implies a bump. A release requires explicit owner instruction, including the intended version. An integration instruction alone does not authorize one.

## Pinning and compatibility

Paper repositories commit a full ELU SHA and the resolved Lake manifest. A paper can use a checked, unreleased commit. Preserve its reachability. Do not rely on a branch name as a reproducibility identifier. The current Lean toolchain is `leanprover/lean4:v4.37.0` and Mathlib is `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. Any upgrade is a separately authorized change.

Review names, binder order, types, definitions, notation, hypotheses, conclusions, constants, instances and simplification behavior. Narrowing a theorem with an extra premise changes compatibility. Document breaking changes and a downstream migration path. Keep old tags, checks and manifests intact.

## When the owner commissions a release

1. Agree on its scope. Update `lakefile.toml`, `registry/results.json` and the changelog together on the working branch. Keep dependency upgrades separate.
2. Integrate through an authorized verified PR. Check a clean exact checkout with no overrides. Use `python3 scripts/check.py release` in ELU and affected papers to collect missing evidence. Reuse an existing complete report only for identical source, environment and checks. An integration pass with skipped checks is insufficient on its own.
3. Record exact commits, toolchain, manifests, commands, results, cache use, review status and outstanding mathematical inputs. The release command writes local evidence only.
4. Confirm the approved version is unused and tag the verified commit. The local push guard requires `FORMAL_RELEASE_TAG` to match the explicitly authorized version tag for that push. Never set it persistently. Preserve published tags. Corrections get a new version.
5. Publish the agreed notes and evidence inside the private repository when authorized. Public visibility, new access and licensing require separate decisions.
