# Developing ELU alongside research papers

## Choose where the mathematics belongs

Use ELU for reusable definitions, standard econometric results, and substantial external theorems. Use each paper repository for its model, assumptions, applications, manuscript correspondence, and submission evidence. ELU builds independently. An application imports ELU and proves the hypotheses it needs.

Before starting, inspect the branch and working tree in every repository you will edit. Read its AGENTS.md and relevant result card. Pin the source manuscript and dependencies before making a correspondence claim.

## Branches and concurrent projects

Keep `main` as the accepted library foundation. Use a focused branch for each coherent mathematical contribution. Agent-created branches use the `codex/` prefix, such as `codex/bilinear-conditional-transfer`. A longer-lived integration branch can coordinate related unfinished work for a paper, provided completed reusable contributions return to `main` regularly.

The initial integration branch is `codex/bilinear-revision`. It holds the inventory and plan for reviewing existing reusable Bilinear work. Its existence does not mean the extraction has been implemented.

Each paper can depend on a different full ELU commit. A paper can use a checked commit from an active branch when required. Record that unreleased status. A completed submission uses an immutable commit with complete relevant verification evidence. Updating the library's main branch never automatically changes a paper's committed dependency.

For multiple local tasks, use independent clones or [Git worktrees](https://git-scm.com/docs/git-worktree). This example creates a new feature branch in a sibling development directory.

```sh
git -C ~/Dropbox/Work/Formal/EconometricsLeanUtilities status --short --branch
mkdir -p ~/Dropbox/Work/Formal/Development
git -C ~/Dropbox/Work/Formal/EconometricsLeanUtilities worktree add -b codex/bilinear-conditional-transfer ~/Dropbox/Work/Formal/Development/ELU-Bilinear-CLT main
```

Use a different worktree for a second project. Worktrees share Git history and branches, but each has its own files, index, build outputs, and checkout. Git normally prevents the same branch from being checked out in two worktrees. Worktree paths contain absolute links to the common repository and should be recreated on each computer.

Coauthors use their own clones and credentials. Avoid editing the same Dropbox working copy from two machines at once. Dropbox synchronization does not replace Git coordination. Commit and push a coherent change before switching machines, then fetch it into the other clone.

## Add ELU as a paper dependency

The following is an illustrative `lakefile.toml` requirement. Replace the placeholder with a real full commit before using it.

```toml
[[require]]
name = "ELU"
git = "git@github.com:DavidRitzwoller/EconometricsLeanUtilities.git"
rev = "<full-40-character-ELU-commit>"
```

Use the paper's pinned compatible Lean and Mathlib versions. Resolve the intended dependency deliberately and review the resulting manifest. Verify that unrelated dependencies did not move. Commit the configuration and manifest together. Bilinear has not yet been changed to depend on ELU in this setup.

## Use a local development version

The pinned Lake version supports [package overrides](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/). They redirect an existing dependency to a worktree without modifying its committed requirement. An override cannot introduce a dependency that the paper has not declared.

Keep the local override file untracked. Use it consistently for Lake build, example compilation, and other development checks. The paper acceptance driver must support passing that override to every Lake invocation before its output can describe a complete local-development check. Current Bilinear acceptance has not yet been adapted for this.

As part of the first extraction, add and test the exact override recipe against the pinned Lake version in both the terminal and editor. Until that recipe and cross-package checks are in place, use a checked full ELU commit for reproducible integration. Final verification runs without an override.

## Complete a shared change

1. Review the mathematical interface, representations, and source provenance.
2. Develop the reusable theorem in ELU and its application in a paper branch. Assign distinct files when several people or agents work concurrently.
3. Run ELU acceptance, inspect the actual declarations and assumptions, and complete the result card and review record.
4. Test the paper against that ELU commit. Record remaining model-specific obligations explicitly.
5. Merge the accepted ELU contribution and create a version tag when a release is warranted.
6. Update the paper to the accepted full commit. Verify its manifest and run both packages' acceptance on the intended revisions.
7. Preserve the manuscript snapshot, dependency closure, commands, reviews, and exact CI results for the paper's milestone or submission.

Two repositories cannot be merged atomically by Git. Merge ELU first, then update the paper. A compatibility adapter can preserve existing paper declarations during migration. The migration must also preserve original proof evidence and source hashes.

## Private dependencies and coauthors

GitHub's [default workflow token](https://docs.github.com/en/actions/concepts/security/github_token) is scoped to the repository running the workflow. When a private paper begins importing ELU, configure read-only ELU access before any Lake dependency or cache resolution. Use a narrowly scoped deploy key or app token stored as a GitHub secret. Keep credentials out of source and logs. The standalone ELU scaffold uses only public dependencies and needs no extra credential.

Set the policy for secret access on pull requests intentionally. Do not use privileged pull-request execution to bypass a clone failure. Test private dependency retrieval in a fresh runner. Coauthors need repository access independently of CI access.

Branches share repository permissions. Keep confidential project material in its paper repository. This setup grants no new collaborator access and creates no GitHub organization.

## Reproduction and maintenance

Use the committed toolchain and manifests. Separate dependency upgrades from mathematical changes. Record real command results and any reuse of pinned dependency caches. Both ELU and the paper have their own axiom audit and kernel replay, with the limitations described in their verification guides.

Follow [VERSIONING.md](../VERSIONING.md) for releases. Follow the migration plan on the revision branch before moving protected Bilinear source. The surrounding workspace guide is [FORMAL_WORKSPACE.md](FORMAL_WORKSPACE.md).
