# P20 · Gaussian arrays with separable covariance

[Gaussian vectors and arrays](topics/arrays.md) · [`GaussianArray`](../../ELU/Probability/Gaussian/Arrays/GaussianArray.lean)

## Statement

For a centered jointly Gaussian array with covariance $A_{ik}B_{jl}$, deterministic row and column maps act by congruence on the respective factors. Both factors may be singular. Empirical centering permits an arbitrary common mean in each column. The columns are indexed first in Lean.

## Proof and interfaces

1. [GaussianArray](../../ELU/Probability/Gaussian/Arrays/GaussianArray.lean) constructs the continuous linear maps, expands the covariance of the finite sums, and transposes the array to handle the other index. Diagonal column covariance gives independence by [Mathlib's Gaussian characteristic function argument](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Distributions/Gaussian/HasGaussianLaw/Independence.lean#L236-L253).
2. [GaussianCentering](../../ELU/Probability/Gaussian/Arrays/GaussianCentering.lean) subtracts population means and then applies the centering matrix. A residual projection off a centered vector and the intercept absorbs the centering matrix.
3. [GaussianRegression](../../ELU/Statistics/Regression/GaussianRegression.lean) flattens the selected columns, verifies the covariance identity for the [Muirhead specialization](L2-muirhead.md), and restores the array. With unit leading diagonal and the stated symmetry, the residuals are independent of the distinguished column and the covariance factor becomes the Schur complement.
4. [GaussianRotation](../../ELU/Probability/Gaussian/Arrays/GaussianRotation.lean) uses the [orthonormal eigenbasis](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Matrix/Spectrum.lean#L129-L151) of the column factor. The rotated columns are independent, with covariance matrices equal to the respective eigenvalues times the row factor. For a positive definite column factor, division by the square roots yields independent vectors with common row covariance and a simultaneous weighted Gram representation on the original space.
5. [GaussianGram](../../ELU/Probability/Gaussian/Arrays/GaussianGram.lean) needs only one strictly positive eigenvalue and two positive diagonal entries in the row factor. The corresponding product has no atoms by [P19](P19-gaussian-atomless.md), hence neither does its sum with the other independent products.

The [example](../../examples/GaussianArray.lean) duplicates rows of a standard Gaussian sample to produce a singular row factor, then checks the regression, rotation and atomlessness conclusions. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/GaussianArray.lean`.
