# Working on ELU and a paper

This is the operating policy for the shared library. The short instructions in each repository’s `AGENTS.md` apply without prior chat history. For workspace setup or a second project see [Formal workspace](FORMAL_WORKSPACE.md).

## Decisions and branches

| Decision | Standing authority |
|---|---|
| Implement, test, update relevant records, commit, push a substantive checkpoint to the assigned working branch | Within the requested task |
| Create another branch, merge into main, tag, publish or change a version | Explicit owner instruction for that action |
| Upgrade Lean or Mathlib, change access or visibility, contact others | Explicit owner instruction for that action |

A milestone instruction can authorize several steps. Do not ask again for decisions already made. A request to implement a proof does not authorize integration or release.

For Bilinear, resume ELU’s `codex/bilinear` and the paper’s `codex/development`. Keep both across sessions. Start with `git status --short --branch`, inspect local changes and the last relevant commit. Switch from clean main to the designated existing branch. Never discard someone else’s changes. Keep accepted main for integration through a pull request. Avoid alternating between main and a working branch to make fixes.

Use independent [Git worktrees](https://git-scm.com/docs/git-worktree) or clones for concurrent workstreams. Coauthors have their own checkouts and credentials. Changes on an ELU branch are visible to everyone with repository access. Keep confidential models and manuscript correspondence in the paper.

## One ordinary session

1. Read the relevant result card and exact hypotheses. Check pinned Mathlib before adding mathematics. Develop reusable work in ELU and establish its application in the paper.
2. Run the [targeted check](VERIFICATION.md) with the changed modules and relevant examples. Avoid a full audit after every edit. Record the checks actually run, scope changes and unresolved inputs. A short update to the existing result card or log usually suffices.
3. Inspect the diff and commit coherent progress. Push to the existing branch at a meaningful checkpoint, when collaborating or before switching machines. Stop when the authorized task and its checks are complete.

Use one agent for routine work. Reserve parallel work for independent mathematics or substantial review with clear file ownership. Avoid repeated inventories, progress polling and parallel reviews of identical material. Rerun a check when inputs change, a failure needs diagnosis or there is a specific outstanding concern.

## Integrate deliberately

Use an existing checkout or worktree override for a paper experiment. For a reproducible checkpoint pin the exact ELU commit in the paper and update the resolved manifest. Bilinear also updates `registry/migrations/current.json`. Remove the override before acceptance. Existing papers keep their own pins until deliberately changed. An unreleased commit is sufficient.

When integration is requested, prepare a focused PR targeting main and inspect the diff, assumptions and verification result. GitHub requires the `verify` check on an up-to-date candidate, resolved review conversations and a PR. No second reviewer is compulsory. The owner decides when to merge. For coordinated work, integrate ELU first, then verify the intended paper pin. Keep commits referenced by papers reachable. Prefer a merge commit for a branch whose commits are pinned.

Keep the active paper branches after routine integrations. For a finished workstream check for open PRs, dirty worktrees, unmerged commits and dependent paper pins. Remove only retired, merged branches after confirming the workstream is complete. Blanket auto-deletion would remove the standing branches too.

## Safeguards

- In a new clone run `python3 scripts/install_hooks.py` on the development branch. The local hooks prevent ordinary commits and direct pushes to main and guard version-tag pushes. Existing custom hooks are left alone. The checks are local aids and can be bypassed. GitHub separately protects main and existing version tags.
- The workflow runs for PRs into main or a manual check. Superseded runs on the same PR cancel. Branch and tag pushes alone do not request verification under this workflow. Manual checks and PRs do not publish. GitHub uses the workflow at the relevant revision, so older revisions may have different triggers.
- Follow [versioning](../VERSIONING.md) for a separately authorized release. A human instruction is a decision recorded in the task. Repository protections enforce the technical gates, not the meaning of a chat message.
- Preserve mathematical contracts and review evidence. Use full original records for historical audits and the exact current pin for today's application. A fresh native ELU module needs no paper extraction record. See [verification](VERIFICATION.md).

## Private dependencies

The paper’s private CI must resolve ELU with read-only access before Lake or Mathlib cache setup. Use the existing deploy key and strict host verification. Keep keys out of source and logs. Never give untrusted fork code the credential. Bilinear’s `docs/ELU_INTEGRATION.md` covers setup and local override syntax. ELU builds independently from the paper.
