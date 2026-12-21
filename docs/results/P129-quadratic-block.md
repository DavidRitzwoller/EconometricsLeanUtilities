# P129 · Dispersion of correlated Gaussian quadratic forms

[Gaussian moments and quadratic forms](topics/gaussian-moments.md) · [`GaussianArray.quadratic_block`](../../ELU/Probability/Gaussian/QuadraticForms/QuadraticBlock.lean)

## Statement and proof blueprint

Let a centered Gaussian array have covariance factors M and G.
The m columns have unit diagonal in G and the sum of squared entries
of G is at most mC. Apply the same symmetric quadratic form to each
column. Write v for its variance. The mean squared error of the
block average about tr(AM) is at most Cv/m. The expected positive
shortfall of the within-block variance below v/2 is at most 17Cv/m.

[ColumnContraction](../../ELU/Algebra/Matrices/ColumnContraction.lean)
constructs two standard vectors with diagonal cross-covariance
and applies [L10](L10-veraar.md). A common square root handles
singular M. [QuadraticContraction](../../ELU/Probability/Gaussian/QuadraticForms/QuadraticContraction.lean)
uses [P128](P128-gaussian-quadratic-fourth.md) to bound the covariance
of squared deviations by 16 Gᵢⱼ² v².
[QuadraticBlock](../../ELU/Probability/Gaussian/QuadraticForms/QuadraticBlock.lean)
sums these inequalities and the exact [P127](P127-gaussian-quadratic.md)
covariances. [DispersionShortfall](../../ELU/Probability/Gaussian/QuadraticForms/DispersionShortfall.lean)
bounds the expected deficit by the variance of the first empirical
moment plus the variance of the second divided by v. Treat v = 0
separately.

## Sources

Native consequence of [Veraar, Corollary 3.5](L10-veraar.md)
and [Mathlib's variance of a sum](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Variance.lean#L314).

## Checks

See the [example](../../examples/QuadraticBlock.lean). Run `python3 scripts/check.py dev examples/QuadraticBlock.lean`. Native proof. Development API. Independent review pending.
