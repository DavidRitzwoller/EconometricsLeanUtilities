# Contributing to ELU

Start with [the workflow](docs/WORKFLOW.md), [standards](STANDARDS.md), and [version policy](VERSIONING.md). The maintainer reviews the mathematical interface before a substantial new proof is divided among contributors.

## Propose a contribution

Search the pinned dependencies for existing results. Prepare a result card using [the template](templates/result-card.md), state the intended mathematics, list dependencies, and show a real use case. Agree on the representation and boundary behavior before building a large API.

Resume the existing branch assigned to the paper. For Bilinear use `codex/bilinear`. A separate workstream needs owner authorization for a new branch. Use independent worktrees for concurrent work. Keep one editor per file during parallel proof work and communicate changes to shared definitions early.

## Prepare review

Add the Lean proof, docstrings, result inventory, and compiled examples together. State every new or strengthened assumption and every remaining open input. Use the [verification levels](docs/VERIFICATION.md). Test affected downstream applications when changing a dependency or API. Preserve exact source and verification provenance when extracting work.

Use the pull-request template to explain the resulting mathematical claim and checks. Keep dependency upgrades separate from proof development. A draft pull request can coordinate unfinished work, but its title and description must clearly state the unfinished status. Agents record their participation and their review limitations.

## Coauthors and access

Each contributor uses their own authenticated clone. Reading a private paper dependency requires access to the private ELU repository. The owner grants collaborator access. Repository branches share access permissions, so unpublished project-specific material belongs in the appropriate paper repository.

This setup retains personal-account ownership under DavidRitzwoller. An organization can be considered later if more granular access management becomes useful. No collaborators or teams are provisioned by the initial setup.

Use existing GitHub authentication and narrowly scoped credentials in automation. Never put credentials in source, Git URLs, manifests, examples, or transcripts. Private dependent-repository CI needs its own read-only authentication before Lake resolves dependencies. See the workflow guide for the integration boundary.
