# P109 · Increasing the variances of independent normals

[Gaussian comparison and perturbations](topics/comparison.md) · [`diffuse_variance_event`](../../ELU/Probability/Gaussian/Likelihood/VarianceInflation.lean)

## Statement and proof blueprint

For positive diagonal variances u and v, the mean log likelihood
ratio under u is half the sum of uᵢ/vᵢ−1−log(uᵢ/vᵢ).
If uᵢ ≥ vᵢ, event probabilities differ by at most the square root of
one eighth the sum of squared relative increases. An increase at
most 2/m² in each of m relative variances thus costs at most √(1/m³).

[VarianceIncrease](../../ELU/Probability/Gaussian/Likelihood/VarianceIncrease.lean)
differentiates x²/2 − x + log(1+x), which is nondecreasing on the
nonnegative half-line. [VarianceInflation](../../ELU/Probability/Gaussian/Likelihood/VarianceInflation.lean)
uses second moments to integrate the exact log density ratio, then
applies [Pinsker's inequality](L7-pinsker.md).

## Sources

Native application of L7 and the [diagonal normal calculation](../../ELU/Probability/Gaussian/Likelihood/DiagonalGaussian.lean#L49).
Pinned Mathlib supplies the [derivative of the logarithm](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean#L56)
and the [mean value theorem](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Calculus/Deriv/MeanValue.lean#L121).

## Checks

See the [example](../../examples/VarianceInflation.lean). Run `python3 scripts/check.py dev examples/VarianceInflation.lean`. Native proof. Development API. Independent review pending.
