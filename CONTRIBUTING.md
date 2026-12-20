# Contributing to ELU

1. Check [Mathlib](https://leanprover-community.github.io/mathlib4_docs/) and the [result index](docs/results/README.md) first.
2. Follow the [mathematical standards](STANDARDS.md). Place reusable proofs under `ELU/`. For a named theorem from the literature, follow the [literature guide](docs/LITERATURE.md).
3. Add a [result card](templates/result-card.md), a compiled example and an index entry. Update `ELU.lean` and the [registry](registry/results.json). Use `{"kind": "native"}` for original code.
4. Run [targeted checks](docs/VERIFICATION.md). Describe changes to hypotheses or interfaces in the pull request.

See [workflow](docs/WORKFLOW.md) and [versioning](VERSIONING.md) for integration and releases.
