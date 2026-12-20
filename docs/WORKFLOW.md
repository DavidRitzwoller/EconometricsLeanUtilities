# Development workflow

Follow [AGENTS.md](../AGENTS.md) in every checkout. Use the designated development branch. Preserve unrelated work and commits pinned by consumers. See [working across repositories](FORMAL_WORKSPACE.md) for concurrent development.

## Development

Run `git status --short --branch` before editing. In a new checkout run `python3 scripts/install_hooks.py` once on the development branch. Use [focused checks](VERIFICATION.md) during development. Commit coherent changes and push substantive checkpoints to the assigned branch.

Creating branches, merging, changing versions or dependencies, tagging, publishing, changing access or contacting others require explicit owner instruction. A milestone instruction may authorize several steps. Routine proof work does not authorize a release.

## Integration

Open a pull request against `main`. Review assumptions and compatibility, resolve conversations and require the `verify` check on an up-to-date candidate. Use a merge commit to preserve pinned revisions. Retain active branches. Never push directly to `main`.

CI runs on pull requests and manual dispatch. Only a separately authorized [release](../VERSIONING.md) creates a tag. The local hooks guard commits and pushes to `main` and version-tag pushes.
