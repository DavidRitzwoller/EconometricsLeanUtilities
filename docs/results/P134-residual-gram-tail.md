# P134 · Gram changes after block regression

[Regression and projections](topics/regression.md) · [`GaussianArray.residual_gram_tail`](../../ELU/Statistics/Covariance/ResidualGramTail.lean)

## Statement

[GaussianArray.residual_gram_tail](../../ELU/Statistics/Covariance/ResidualGramTail.lean) compares the unnormalized Gram entries of a Gaussian array and its population residuals from regression on m selected coordinates. The column covariance has unit diagonal and quadratic bounds c and C with c positive. The row factors on the two diagonal entries equal one. The probability of exceeding the explicit change coefficient times L is at most 8m exp(−L) for any L ≥ 0, including when the rows coincide.

## Proof blueprint

1. The [operator bounds](../../ELU/Statistics/Covariance/RegressionBound.lean) use the positive square root, the principal inverse and the contraction obtained by selecting coordinates. This bounds the coefficient operator by C/c.
2. Expand the [inner product difference](../../ELU/Statistics/Covariance/ResidualGramChange.lean). It depends only on the selected coordinates and the projections along the regression coefficients. Bound the three terms by Cauchy–Schwarz.
3. The four vectors have m coordinates each. [Gaussian coordinate tails](../../ELU/Statistics/Covariance/RegressionCoordinates.lean) and a union bound complete the proof, without assuming that the two rows are independent.

This is an internal derivation using P132 and the previous Gaussian coordinate and square root results. The underlying inverse identity is [Matrix.inv_eq_left_inv](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean).

## Checks

See the [example](../../examples/ResidualGramTail.lean). Run `python3 scripts/check.py dev examples/ResidualGramTail.lean`. Native proof. Development API. Independent review pending.
