# P110 · Gaussian means and the constant direction

[Gaussian comparison and perturbations](topics/comparison.md) · [`constant_noise_distance`](../../ELU/Probability/Gaussian/Arrays/ConstantComparison.lean)

## Statement and proof blueprint

[ShiftedArray](../../ELU/Probability/Gaussian/Arrays/ShiftedArray.lean) constructs a
Gaussian array with one common mean per column, computes the first
two moments and proves measurability of event probabilities.
[ConstantNoise](../../ELU/Probability/Gaussian/Arrays/ConstantNoise.lean) integrates
the means against independent N(0,a/n) laws. This adds aP to the row
covariance, where P is orthogonal projection onto constants.
[ConstantComparison](../../ELU/Probability/Gaussian/Arrays/ConstantComparison.lean)
removes a common row sum and applies [P109](P109-variance-inflation.md)
conditionally on the remaining noise. A relative increase at most
2/m² in the constant variance costs at most √(1/m³) on any event.

## Sources

Native proof using [Gaussian convolution](../../ELU/Probability/Gaussian/Perturbation/Smoothing/NoiseMoments.lean#L31),
[measurable Gaussian samples](../../ELU/Probability/Gaussian/Arrays/GaussianArrayParameter.lean#L42),
and pinned Mathlib's [Gaussian translations](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Distributions/Gaussian/Basic.lean#L224)
and [covariance under translation](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Covariance.lean#L99).

## Related calculation

[MeanProjection](../../ELU/Algebra/Projections/MeanProjection.lean) works in the original finite coordinates. Its matrix with entries $1/n$ sends a vector to the constant vector at its sample mean. Symmetry is immediate, and the quadratic form is the square of the sum divided by the number of coordinates. This proves positive semidefiniteness even with the total convention for the empty index type.

## Checks

See the [example](../../examples/ConstantNoise.lean). Run `python3 scripts/check.py dev examples/ConstantNoise.lean`. Native proof. Development API. Independent review pending.
