# Versions, compatibility, and releases

## Current status

The package version is `0.2.0`. It adds eight regression and conditional-moment modules to the unchanged three probability modules released in `0.1.0`. The earlier tag and evidence remain intact. Its tag is created after independent ELU and downstream Bilinear acceptance. Git tags and the migration verification record identify the exact released commit.

The initial compatibility baseline is Lean `leanprover/lean4:v4.37.0` and Mathlib commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The committed Lake manifest also records exact transitive revisions. A new library release must build in one coherent pinned environment with its downstream consumers.

## Dependency selection

Paper repositories record ELU by full commit SHA in their Lake configuration and commit the resolved manifest. Also record a release tag, when one exists, for human readers. Development may use an unreleased branch's exact commit after relevant checks. A branch name is a moving reference and cannot identify a reproducible submission by itself.

Local development may redirect an existing dependency to a worktree. Record the worktree commit and any dirty changes when reporting development checks. Release and paper-submission verification runs without local overrides and uses the committed dependency closure.

## Compatibility policy

Before `1.0.0`, additive development may be released as a minor version. Breaking changes require a minor increment and a prominent migration note. Patch releases preserve public interfaces. After `1.0.0`, additive compatible results increment the minor version, compatible repairs increment the patch version, and incompatible changes increment the major version.

Compatibility covers declaration names, parameter order, definitions, instances, notation, hypotheses, conclusions, and uniformity of constants. An added variance assumption can narrow a theorem's applicability even when its name stays the same. Default simplification behavior can affect downstream proofs and also needs review.

Lean or Mathlib upgrades use a separate branch and a new compatibility record. Classify their version impact according to the actual API and required toolchain change. Preserve the old release and pins so papers can continue to use them.

## Release process

1. Complete the scoped mathematical results and their inventories, applications, and reviews.
2. Update CHANGELOG.md with API changes, scope, open inputs, and migration instructions.
3. Check a fresh checkout at the candidate commit with no local dependency overrides. Record any pinned dependency cache use.
4. Run acceptance in ELU and affected paper repositories. Verify GitHub Actions on the exact candidate commit.
5. Record the compatibility tuple, verification evidence, reviewer identities, and downstream commits.
6. Tag an immutable version only after its scope and evidence are complete. Publish release notes inside the private repository.

Release metadata may name a candidate commit whose source was checked before the later tag was created. Explain that relationship explicitly. Do not silently move tags or overwrite historical reports. If a flaw is discovered, issue a correction with its affected versions and mathematical consequences.

Public visibility and selection of an open-source license are separate owner decisions. A private version tag does not authorize public distribution.
