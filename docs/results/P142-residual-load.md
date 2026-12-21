# P142 · Local covariance bounds for regression

[Regression and projections](topics/regression.md) · [`GaussianVector.residualLoad_moment`](../../ELU/Statistics/Regression/ResidualLoadMoment.lean)

## Statement

[residualLoad](../../ELU/Statistics/Regression/ResidualLoad.lean) adds the reciprocal sample size and the squared coordinates of the direction of a vector and its image under a symmetric matrix. The direction is zero at the origin. [residual_removalBound](../../ELU/Statistics/Regression/RemovedCovariance.lean) controls both mixed covariances and the covariance of the removed components using the loads of just the two rows. It assumes uniform bounds for the absolute row totals and the upper quadratic form of a positive semidefinite matrix.

[GaussianVector.residualLoad_moment](../../ELU/Statistics/Regression/ResidualLoadMoment.lean) bounds the norm of order twice any positive integer. The Gaussian vector may be supported on a linear subspace. The matrix in the load need not be its covariance.

## Proof blueprint

Expand the intercept and the rank-one term. Control a mixed product by the squared coordinates. Apply the upper quadratic bound to each removed row, then use [positivity on sums and differences of coordinate vectors](../../ELU/Algebra/Matrices/CovarianceEntries.lean) for off-diagonal entries. Expanding the fitted covariance costs at most three such bounds. For the moments, apply [the directional inequality](../../ELU/Algebra/Projections/DirectionNorm.lean) to a coordinate and a matrix row at double the order. Apply Hölder and add the [constant norm](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Function/LpSeminorm/LpNorm.lean#L123).

Internal derivation. The example gives a sufficient local condition for a fitted variance of at least one half.

## Checks

See the [example](../../examples/ResidualLoad.lean). Run `python3 scripts/check.py dev examples/ResidualLoad.lean`. Native proof. Development API. Independent review pending.
