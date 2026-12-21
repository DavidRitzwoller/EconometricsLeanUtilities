# P127 · Gaussian quadratic forms with independent coefficients

[Gaussian moments and quadratic forms](topics/gaussian-moments.md) · [`GaussianVector.quadratic_variance`](../../ELU/Probability/Gaussian/QuadraticForms/GaussianQuadratic.lean)

## Statement and proof blueprint

For a centered Gaussian vector with covariance M and symmetric A,
the mean of the quadratic form is tr(AM) and the variance is
2 tr(AMAM). Two forms with coefficient matrices A and B on columns
a and b of a separable array have covariance
2 Gₐᵦ² tr(AMBM), where G is the column covariance factor and B is
symmetric. Singular M is allowed.

[GaussianQuadratic](../../ELU/Probability/Gaussian/QuadraticForms/GaussianQuadratic.lean)
expands the ordered pairs and uses [P126](P126-sample-correlation.md).
[WickTrace](../../ELU/Probability/Gaussian/QuadraticForms/WickTrace.lean) identifies the traces
by exchanging the last two indices in the first connected contraction.
[IndependentQuadratic](../../ELU/Probability/Gaussian/QuadraticForms/IndependentQuadratic.lean)
fixes the independent coefficient input, applies Chebyshev at K times
the conditional standard deviation, and integrates the section bounds.
The strict exceedance probability is at most 1/K² for K positive.

## Sources

Native proof using [Mathlib's covariance expansion](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Covariance.lean#L253)
and its [zero variance identity](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Variance.lean#L172).
The latter handles the case where the random standard deviation vanishes.

## Checks

See the [example](../../examples/GaussianQuadratic.lean). Run `python3 scripts/check.py dev examples/GaussianQuadratic.lean`. Native proof. Development API. Independent review pending.
