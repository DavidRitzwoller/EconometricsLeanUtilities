# P137 · Variance of a quadratic mixture and grid bounds

[Estimation and selection](topics/selection.md) · [`grid_square_bound`](../../ELU/Probability/Conditional/GridMoment.lean)

## Statement

For a finite-valued symmetric matrix independent of a centered Gaussian vector, the variance of its quadratic form equals the variance of the covariance-weighted trace plus the mean of the fixed-matrix quadratic variance. A separate grid lemma turns pointwise expectation bounds on nonnegative quantities into a simultaneous probability bound on a fixed finite nonempty grid.

## Proof blueprint

[QuadraticMixture](../../ELU/Statistics/Selection/QuadraticMixture.lean) expands the first two moments by finite choice, then subtracts the square of the mean. [GridMoment](../../ELU/Probability/Conditional/GridMoment.lean) applies the moment bound at each grid point and sums the resulting exceptional probabilities.

## Mathlib inputs

[the second-moment identity](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Variance.lean#L251)

## Example and review

The [example](../../examples/QuadraticMixture.lean) shows why an independent mask of fixed size contributes no variation in the trace under identity covariance. Run `python3 scripts/check.py dev examples/QuadraticMixture.lean`.

Native proof. Development API. Independent review pending.
