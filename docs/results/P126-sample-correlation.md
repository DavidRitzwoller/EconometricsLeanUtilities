# P126 · Sample correlation and covariance concentration

[Probability and moment inequalities](topics/inequalities.md) · [`GaussianArray.sampleCov_tail`](../../ELU/Statistics/Covariance/SampleCovariance.lean)

## Statement and proof blueprint

[SampleCorrelation](../../ELU/Statistics/Covariance/SampleCorrelation.lean)
uses divisor n and identifies one minus squared sample correlation
with the residual fraction of centered sum of squares. Apply
[the regression identity](../../ELU/Algebra/Residualization.lean#L95)
and cancel positive factors.

[GaussianInnerProduct](../../ELU/Probability/Gaussian/Concentration/GaussianInnerProduct.lean)
flattens a centered separable Gaussian array with covariance factors
A and B. The inner product of columns j and l has mean tr(A) Bⱼₗ and
variance (Bⱼⱼ Bₗₗ + Bⱼₗ Bₗⱼ) times the sum of squared entries of A.
Expand the covariance of the products and cancel the first pairing.
This includes equal columns and singular A.

[SampleCovariance](../../ELU/Statistics/Covariance/SampleCovariance.lean)
bounds the probability of error exceeding t by 8R/t² when the
normalized trace differs from one by at most t/2 and the sum of
squares is bounded by n²R. Apply Chebyshev to the centered sum.
For a population correlation with absolute value at most 1−c,
entry errors of at most c/64 imply that one minus squared sample
correlation is at least c/2. This follows from
[the scale comparison](../../ELU/Analysis/Inequalities/ParameterPerturbation.lean#L40).

## Sources

Native argument using [Gaussian fourth moments](../../ELU/Probability/Gaussian/Moments/GaussianMoments.lean#L26)
and [Mathlib's Chebyshev inequality](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Variance.lean#L422).

## Checks

See the [example](../../examples/SampleCorrelation.lean). Run `python3 scripts/check.py dev examples/SampleCorrelation.lean`. Native proof. Development API. Independent review pending.
