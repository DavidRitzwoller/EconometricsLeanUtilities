# P154 · Marginal terms in a covariance rectangle

## Statement

For two measurable even events on Gaussian arrays with independent columns, change the left and right marginal covariances separately. Allow the cross block to depend on both changes. [marginalRectangle_bound](../../ELU/Probability/MarginalRectangle.lean) bounds the difference between the mixed increment and the increment with both margins frozen. Each of the three changed corners must admit a common independent noise variance, a spectral lower bound and a common extension along the cross ray. The relative entrywise displacement times the row count must be at most 3/4.

## Proof blueprint

* [Transfer](../../ELU/Probability/FunctionalTransfer.lean) the centered pairing of even functions to white coordinates, then use the [tensor difference](P89-tensor-difference.md) and [cross estimates](P90-cross-estimates.md) to [compare](../../ELU/Probability/CrossFunctional.lean) two such pairings.
* [Compare the scores](../../ELU/Probability/MarginalCross.lean) by applying this result to the conditional indicator and the indicator multiplied by the centered quadratic score. The unchanged margin has zero score.
* [Expand each corner](../../ELU/Probability/MarginalCorner.lean) by the [marginal endpoint estimate](P95-marginal-endpoints.md). Subtract the two single changes from the joint change. The two first variations reduce to cross-block differences. The three quadratic errors add.

## Sources

Native finite difference argument using [Janson's Gaussian chaos results](L9-janson.md) through P89 and P90. See also the pinned [Mathlib L² inner product](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Function/L2Space.lean#L139).

## Checks

See the [example](../../examples/MarginalRectangle.lean). Run `python3 scripts/check.py dev examples/MarginalRectangle.lean`. Native proof. Development API. Independent review pending.
