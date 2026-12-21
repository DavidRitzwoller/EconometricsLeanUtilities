# P110 · Gaussian means and the constant direction

## Statement and proof blueprint

[ShiftedArray](../../ELU/Probability/ShiftedArray.lean) constructs a
Gaussian array with one common mean per column, computes the first
two moments and proves measurability of event probabilities.
[ConstantNoise](../../ELU/Probability/ConstantNoise.lean) integrates
the means against independent N(0,a/n) laws. This adds aP to the row
covariance, where P is orthogonal projection onto constants.
[ConstantComparison](../../ELU/Probability/ConstantComparison.lean)
removes a common row sum and applies [P109](P109-variance-inflation.md)
conditionally on the remaining noise. A relative increase at most
2/m² in the constant variance costs at most √(1/m³) on any event.

## Sources

Native proof using [Gaussian convolution](../../ELU/Probability/NoiseMoments.lean#L32),
[measurable Gaussian samples](../../ELU/Probability/GaussianArrayParameter.lean#L43),
and pinned Mathlib's [Gaussian translations](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Distributions/Gaussian/Basic.lean#L224)
and [covariance under translation](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Covariance.lean#L99).

## Checks

See the [example](../../examples/ConstantNoise.lean). Run `python3 scripts/check.py dev examples/ConstantNoise.lean`. Native proof. Development API. Independent review pending.
