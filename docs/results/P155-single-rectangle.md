# P155 · Changes at one cross correlation

## Statement

For two pairs with unit variances, take a lower covariance bound of 4a and bound each original cross correlation by 1 − 4a in absolute value. The [neighborhood results](../../ELU/Probability/PairNeighborhood.lean) control all cross displacements of size at most e ≤ a/16, including the enlargement along a common ray. They allow replacing both margins by identity when the marginal entrywise deviations are at most a/4.

[entryRectangle_bound](../../ELU/Probability/SingleRectangle.lean) bounds a rectangular covariance change with only one nonzero cross entry by 24 times the cross constant times (|u| + e)e, where u is its original value. Only one event needs row sign symmetry. [MarginalCorner.cross_change](../../ELU/Probability/MarginalCrossChange.lean) bounds the simultaneous change of the margins and cross block for two even events.

## Proof blueprint

1. The spectral cost of perturbing a four-row block is at most four times its largest entrywise change. The single-entry block has lower bound 1 − |x|.
2. Use [P90](P90-cross-estimates.md) twice for the two differences at identity margins. The initial correlation u can vanish.
3. Apply the conditional smoothing representation at both cross blocks. Difference the pairings by bilinearity, retaining one even function. Use [P154](P154-marginal-rectangle.md) for the resulting two changes of pairing with the first order norm estimate from [P95](P95-marginal-endpoints.md).

## Sources

Native argument. The coordinate matrix uses the pinned [Mathlib matrix basis](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Matrix/Basis.lean#L59).

## Checks

See the [example](../../examples/SingleRectangle.lean). Run `python3 scripts/check.py dev examples/SingleRectangle.lean`. Native proof. Development API. Independent review pending.
