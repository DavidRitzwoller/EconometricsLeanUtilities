# P158 · Positional corrections for Gram covariances

## Statement

[GramRemoval.rectangle](../../ELU/Probability/GramPairRectangle.lean) estimates the mixed change of the covariance of two absolute weighted Gram threshold events with the same weights. Each positional correction retains just one transformed cross entry at identity margins. The theorem assumes unit variances, a lower bound on the four-row covariance, and bounds on the removed covariances. The coefficients are uniform in the real threshold and weights.

## Proof blueprint

1. [Relabel the four rows](../../ELU/Probability/GramPairBlock.lean) by two copies of the pair index. The two one-sided covariances contain the left and right transforms respectively.
2. Use [unit variance and the lower bound](../../ELU/Probability/UnitPairGeometry.lean) to control the cross correlations. Each projection changes an entry by at most three times the common removal bound.
3. Apply [P156](P156-pair-rectangle.md) and [P157](P157-pair-rectangle-rate.md). [The single-entry estimates](../../ELU/Probability/GramEntryRectangle.lean) include a uniform bound of four, also valid for the original mixed difference.

## Sources

Native argument using the Gaussian Gram representation from [P150](P150-shared-gram-transfer.md), the covariance rectangle and the pinned [Mathlib Hermitian matrix conventions](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/LinearAlgebra/Matrix/Hermitian.lean#L65).

## Checks

See the [example](../../examples/GramPairRectangle.lean). Run `python3 scripts/check.py dev examples/GramPairRectangle.lean`. Native proof. Development API. Independent review pending.
