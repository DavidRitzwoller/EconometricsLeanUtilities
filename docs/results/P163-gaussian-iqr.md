# P163 · Gaussian interquartile fit

[Empirical distributions and quantiles](topics/empirical.md) · [`tendsto_gaussianIQRVariance`](../../ELU/Statistics/EmpiricalDistributions/GaussianIQR.lean)

## Statement

[tendsto_gaussianIQRVariance](../../ELU/Statistics/EmpiricalDistributions/GaussianIQR.lean) proves relative consistency of the variance estimated by squaring the ratio of the empirical and standard Gaussian interquartile ranges. The sole distributional hypothesis is pointwise convergence of the empirical CDF at cutoffs multiplied by the true positive standard deviation. The index filter and finite nonempty family can vary. Each observation label has equal weight.

## Proof blueprint

1. Define the [empirical CDF](../../ELU/Statistics/EmpiricalDistributions/EmpiricalCDF.lean) with a weak comparison and the [quantile](../../ELU/Statistics/EmpiricalDistributions/EmpiricalQuantile.lean) by an infimum. Measurability follows by testing a countable family of rational cutoffs.
2. [Trap each normalized quantile](../../ELU/Statistics/EmpiricalDistributions/EmpiricalInversion.lean) between two points around the target. Strict increase gives a gap in probability at both points.
3. Obtain the [Gaussian quartiles](../../ELU/Statistics/EmpiricalDistributions/GaussianQuartile.lean) by strict positivity of the density and symmetry. Take the difference, square and normalize.

## Sources

Native proof with pinned Mathlib results on [measurability from open rays](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Constructions/BorelSpace/Order.lean#L706), [positive derivatives](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Calculus/Deriv/MeanValue.lean#L386) and [Gaussian density positivity](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Distributions/Gaussian/Real.lean#L62).

## Checks

See the [example](../../examples/GaussianIQR.lean). Run `python3 scripts/check.py dev examples/GaussianIQR.lean`. Native proof. Development API. Independent review pending.
