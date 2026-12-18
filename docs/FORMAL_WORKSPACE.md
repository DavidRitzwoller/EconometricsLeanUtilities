# Lean formalization workspace

Start with the target repository’s `AGENTS.md` and `git status --short --branch`. Each repository carries its own instructions for fresh chats and coauthors. The full operating policy is in `EconometricsLeanUtilities/docs/WORKFLOW.md` under `~/Dropbox/Work/Formal`. In a standalone ELU clone use `docs/WORKFLOW.md`. Historical plans and release notes describe earlier stages.

| Checkout | Active branch | Contents |
|---|---|---|
| EconometricsLeanUtilities | `codex/bilinear` | Reusable econometrics and probability proofs for this project |
| Bilinear | `codex/development` | Model, assumptions, manuscript correspondence and applications |
| Either repository | `main` | Accepted work, through verified pull requests only |

## Resume in a new chat

A request to continue work means resume the designated branch. Inspect local changes and the last checkpoint. Keep unrelated work intact. Do not create a branch for the session. On this Mac, `~/.codex/AGENTS.md` points here for Formal work from other folders. The repository instructions travel with Git. An unrelated chat on another computer can be started with this sentence.

> Read the Formal workspace and target repository AGENTS.md files, then resume the designated development branch. Use the development checks and stop at a checkpoint unless I request integration or release.

In a fresh clone, check out the existing branch and run `python3 scripts/install_hooks.py` once. Do not replace custom hooks. Before the workflow changes reach main, clone or switch directly to the development branch.

## Daily routine

1. Work in the smallest relevant scope. Use `python3 scripts/check.py dev ELU.Algebra.LeastSquares examples/LeastSquares.lean` in ELU or `python3 scripts/check.py dev Bilinear.Algebra.FWL examples/ELURegressionConsumer.lean` in Bilinear, substituting the actual affected modules and examples.
2. Update the relevant mathematical record or a short work-log entry. Keep records of assumptions, open inputs and verification separate. Commit coherent changes, push substantive checkpoints to the existing branch and stop. One agent is the default for routine work.
3. Use `python3 scripts/check.py integration` at integration time. A pull request targeting main runs this gate. Avoid duplicating a passing run on identical inputs. Use `python3 scripts/check.py release` only for deliberate full evidence. The plain command remains full acceptance.

Obtain explicit owner instruction for new branches, merges, numbered releases, toolchain upgrades, access or visibility changes, and external communications. One authorization covers the described milestone. No automatic release follows a merge. Compatible changes accumulate until an intentional patch release.

## Start another paper

Keep a separate paper repository with a manuscript snapshot, result ledger and an assigned working branch. Add an ELU branch for independent shared work only when authorized. Give each paper its own exact ELU commit, Lean toolchain and Lake manifest. Use independent worktrees or clones for simultaneous checkouts. Coauthors use their own credentials and clones. Avoid simultaneous writes to a Dropbox checkout.

Copy the short working agreement from the tracked ELU `AGENTS.md` into the new repository and specify its branch, source, verification commands, and mathematical assumptions. Adapt the checks to that project. Keep reusable proofs in ELU, private applications in the paper, and published evidence intact. For a local override and safe pin update see Bilinear’s `docs/ELU_INTEGRATION.md`.

This guide is mirrored from `EconometricsLeanUtilities/docs/FORMAL_WORKSPACE.md`. Update the tracked guide first and refresh this workspace copy when policy changes.
