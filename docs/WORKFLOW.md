# Development workflow

Follow [AGENTS.md](../AGENTS.md) in every checkout. Use the designated development branch. Preserve unrelated work and commits pinned by consumers. See [working across repositories](FORMAL_WORKSPACE.md) for concurrent development.

## Development

Run `git status --short --branch` before editing. In a new checkout run `python3 scripts/install_hooks.py` once on the development branch. Use [focused checks](VERIFICATION.md) during development. Commit coherent changes and push substantive checkpoints to the assigned branch.

Record the commands, revisions and scope of passing checks. Reuse that evidence when the relevant sources, imports, dependency pins, toolchain and check scripts are unchanged. A saved milestone or a new session alone needs no repeat. A changed interface calls for checks of its affected users. Revisit mathematical correspondence when the underlying claim, definitions or assumptions change.

Creating branches, merging, changing versions or dependencies, tagging, publishing, changing access or contacting others require explicit owner instruction. A milestone instruction may authorize several steps. Routine proof work does not authorize a release.

## Integration

For a pull request against `main`, review assumptions and compatibility, resolve conversations and require the `verify` check on the up-to-date merge candidate. Use a merge commit to preserve pinned revisions. Retain active branches. Never push directly to `main`.

The [CI workflow](../.github/workflows/ci.yml) runs integration on each pull request candidate and again on the actual commit pushed to `main`. A newer candidate supersedes an unfinished check on the same PR. Every push to `main` gets its own run. Review the outcome of both checks. Skip duplicate local runs.

Use manual dispatch or local integration only on explicit request or when a specific verification problem requires the full suite. Only a separately authorized [release](../VERSIONING.md) creates a tag. The local hooks guard commits and pushes to `main` and version-tag pushes.
