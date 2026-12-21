# P44 · Gaussian comparison in location and log standard deviation

[Normal approximation](topics/normal.md) · [`abs_tail_error_of_cdf`](../../ELU/Probability/Distributions/CdfTail.lean)

## Scope and proof

1. [CdfTail](../../ELU/Probability/Distributions/CdfTail.lean) identifies the strict distribution function with the left limit by [StieltjesFunction.measure_Iio](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Measure/Stieltjes.lean) and [measure_cdf](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/CDF.lean). For a positive threshold the probability of the closed two-sided tail is the sum of the lower closed tail and the complement of the upper open half-line. For a nonpositive threshold it is one. A uniform CDF bound transfers with factor two for any two probability laws.
2. [CdfStandardization](../../ELU/Probability/Distributions/CdfStandardization.lean) undoes standardization by a positive scale using [the Gaussian affine map identities](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Distributions/Gaussian/Real.lean). The comparison includes almost everywhere measurable random variables.
3. [GaussianLocationScale](../../ELU/Probability/Gaussian/Arrays/GaussianLocationScale.lean) uses the standard normal density bound and the bound on the density times its argument in [P10](P10-gaussian-bounds.md). Differentiate the CDF at $x\exp(t)$ with respect to $t$. The [mean value theorem](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Calculus/MeanValue.lean) gives a uniform CDF error of at most $|u-v|/\sigma+|\log(\sigma/\tau)|$ for positive scales $\sigma,\tau$ and locations $u,v$. A second use of the theorem bounds half the log variance ratio if that ratio is bounded away from zero.

## Checks

[Example](../../examples/GaussianLocationScale.lean) checks an atom at the threshold, different locations and unequal scales. Run `python3 scripts/check.py dev examples/GaussianLocationScale.lean`. Native proof. Development API. Independent review pending.
