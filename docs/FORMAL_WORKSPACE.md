# Working across repositories

Keep reusable mathematics in ELU and applications in their own repositories. Use a separate checkout or Git worktree for each concurrent workstream. Reuse its assigned branch across sessions.

Pin each consumer to a full ELU commit or immutable release tag and commit its Lake manifest. Consumers can advance independently. Remove local overrides before verification. Keep private credentials out of source and CI logs.

See [workflow](WORKFLOW.md) for integration and [versioning](../VERSIONING.md) for releases.
