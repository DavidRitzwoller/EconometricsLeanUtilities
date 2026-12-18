# Formal research workspace

This guide describes the common workflow for projects under `~/Dropbox/Work/Formal`. Its canonical tracked copy is `EconometricsLeanUtilities/docs/FORMAL_WORKSPACE.md`. A convenience copy lives at `Work/Formal/FORMALIZATION_WORKFLOW.md`. When changing the guide, update the tracked copy and refresh the convenience copy together.

## Workspace map

| Location under Work/Formal | Purpose |
|---|---|
| `EconometricsLeanUtilities/` | Private shared library, package and namespace `ELU` |
| `Bilinear/` | Formalization of Robust Inference for Bilinear Regression |
| `Development/` when needed | Separate worktrees for concurrent mathematical work |
| One directory per future paper | Its model, manuscript correspondence, application proofs, and verification |

The library repository is [DavidRitzwoller/EconometricsLeanUtilities](https://github.com/DavidRitzwoller/EconometricsLeanUtilities). Start with its README.md, AGENTS.md, docs/WORKFLOW.md, STANDARDS.md, and VERSIONING.md. Its initial revision branch is `codex/bilinear-revision`.

## Begin a new paper

1. Create a separate private paper repository and record the writing master. Preserve an exact manuscript snapshot and hash.
2. Inventory intended theorem statements, primitive assumptions, external mathematical inputs, and open proof obligations. Review the statements before large-scale implementation.
3. Select a compatible Lean version, exact Mathlib revision, and full ELU commit. Commit the toolchain, package configuration, and resolved manifest. An existing paper can remain on an earlier library version.
4. Search the pinned libraries before proving new infrastructure. Put reusable mathematical results in ELU and paper applications in the paper repository.
5. Define a single local and CI acceptance command. Include all maintained modules, compiled examples, a transitive axiom audit, and package kernel replay. Track mathematical correspondence separately from compilation.
6. Record work in small reviewed milestones. Preserve prior evidence when the manuscript, assumptions, or formal statements change.

ELU now contains probability infrastructure, finite regression algebra, and conditional-moment tools, and Bilinear imports a full pinned ELU commit while preserving its original authored declarations through adapters. The revision branches record the proposals and successive migrations. Bilinear’s current catalog selects immutable records for each completed extraction. The source and toolchain remain pinned, with historical verification evidence preserved.

## Work on several projects

Use independent clones or Git worktrees with separate working directories. Each contribution has a focused branch. Agent-created branches use `codex/`. An integration branch may coordinate a paper's related contributions, while accepted reusable results are merged back regularly.

For terminal and editor integration, follow the pinned Lake development recipe in ELU's docs/WORKFLOW.md and Bilinear's docs/ELU_INTEGRATION.md. Local overrides are development aids. A submission records the actual full ELU commit and verifies without an override.

Coauthors use their own clones, credentials, and assigned files. Fetch and merge reviewed changes through Git. Avoid simultaneous editing of one Dropbox working copy across computers. Branches share permissions, so project-confidential material stays in the appropriate paper repository.

## Preserve research evidence

A result can compile while its intended mathematical interpretation still needs review. Record statement status, proof status, actual commands, source and dependency commits, reviews, and outstanding inputs separately. An agent review is identified as such. An external citation becomes a proved input only when its actual formal theorem and hypotheses have been checked.

Before moving verified code between repositories, record the old commit, source bytes and hashes, declaration names, target commit, and adapter proofs. Re-run both packages' verification and preserve historical reports. Do not update hashes merely to make an old verification claim pass against new code.

## Release a paper milestone

Use an immutable library commit, preserve the manuscript snapshot, and record the paper's exact source commit and dependency closure. Check both packages and inspect CI on those revisions. Follow ELU's version policy for library tags. No automatic library upgrade is required for an existing paper.

Both repositories initially remain private under DavidRitzwoller. Private cross-repository CI needs explicit read-only authentication when the dependency is introduced. Collaborator invitations, an organization, public distribution, and licensing are owner decisions.
