# P132 · Population regression on nested blocks

[Regression and projections](topics/regression.md) · [`GaussianArray.indep_nested_regressions`](../../ELU/Statistics/Regression/GaussianBlockRegression.lean)

## Statement

[GaussianArray.block_regression](../../ELU/Statistics/Regression/GaussianBlockRegression.lean) gives the full Schur complement covariance and joint independence from the selected regressors. For two nested selections, [GaussianArray.indep_nested_regressions](../../ELU/Statistics/Regression/GaussianBlockRegression.lean) gives independence of the pair of residual arrays from the smaller block. The row covariance may be singular. The column factor is positive definite. Both selections are injections.

## Proof blueprint

1. Use [matrix inverse identities](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L208-L215) for the selected principal block in [the normal equations](../../ELU/Statistics/Regression/BlockRegression.lean). Multiplication by the larger residual map annihilates the fitted part of the smaller regression.
2. Stack the linear maps in [IndependentColumnMaps](../../ELU/Statistics/Regression/IndependentColumnMaps.lean) and apply the independent row block result after transposition.
3. Apply those equations to the regressor map and the residual map. [BlockResidual](../../ELU/Statistics/Regression/BlockResidual.lean) keeps the removed columns as zeros and identifies the singleton with ordinary regression when its variance factor is one. The nesting identity lets us recover the larger regression from the smaller residuals by a measurable map.

This is an internal derivation using finite linear algebra and Gaussian arrays. It requires no new external theorem.

## Checks

See the [example](../../examples/BlockRegression.lean). Run `python3 scripts/check.py dev examples/BlockRegression.lean`. Native proof. Development API. Independent review pending.
