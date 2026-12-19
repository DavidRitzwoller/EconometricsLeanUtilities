# Architecture and mathematical boundaries

## Dependencies

The direction is Lean → Mathlib → ELU → paper repositories. ELU must build without a private paper checkout. Paper applications import a full ELU commit and prove that their models satisfy its hypotheses.

Use `ELU` as the package, library, and top-level namespace. Use subject-based module paths such as `ELU.Regression.FWL` and `ELU.Probability.ConditionalLaw`. The probability and regression-algebra modules now exist. Regression algebra uses paths under `ELU.Algebra`, preserving the original module organization. Create additional modules when actual content is admitted. Organize reusable APIs by mathematics and document source authors and theorem numbers alongside them.

Use narrow imports in subject modules. `ELU.lean` imports every maintained mathematical module and is the complete library entry point. Tutorials and diagnostic scripts stay outside that entry point. Introduce cross-cutting notation or instances only when their downstream behavior is understood.

## Theorems from other papers

The [literature catalog](LITERATURE.md) tracks named results under `ELU/Literature/<Key>/`. The statement imports general mathematical foundations. Proof modules import the statement and reusable subject tools. Subject adapters can import the statement without importing proof development. The mathematical source and Lean code provenance are tracked separately.

## Content ownership

ELU houses standard regression algebra, reusable measure and probability facts, asymptotic tools, and substantial external mathematical theorems. A specialized theorem is welcome when its scope is explicit and it has a plausible application.

Each paper retains its manuscript, model assumptions, source snapshots, theorem-to-code correspondence, application proofs, and release evidence. A generic theorem's source citation can live in ELU while its correspondence to a manuscript display lives in the paper.

When a helper mixes general and model-specific ideas, split the mathematics before extraction. Avoid importing the paper merely to reuse a helper. Existing potentially reusable modules still need statement and dependency review.

## File responsibilities

| Location | Responsibility |
|---|---|
| `ELU.lean`, future `ELU/` | Maintained public mathematics |
| `registry/results.json` | Admitted result status and declarations |
| `docs/` | Mathematical guides, design decisions, verification |
| `templates/` | Result and review forms |
| `examples/` | Compiled applications |
| `scripts/` | Inventories, compiled axiom audit, acceptance |
| `.github/` | CI and contribution templates |

Large results receive their own blueprint and result card. They can initially live within ELU. An independent package becomes useful when there is a concrete maintenance or compatibility reason.

## Initial decisions

The owner chose the name ELU and private visibility. The initial GitHub owner remains DavidRitzwoller. The setup retains existing rights conventions and pins. No organization, new license, public site, external library dependency, or theorem release is introduced. The first migration preserves Bilinear's established mathematical statements while moving the reusable implementations into ELU and retaining compatibility adapters.
