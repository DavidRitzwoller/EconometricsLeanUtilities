# P169 · Normal approximation at zero row correlation

[Normal approximation](topics/normal.md) · [`GaussianArray.null_gram_cdf_error`](../../ELU/Asymptotics/NormalApproximation/NullGramCDF.lean)

## Statement

For a Gaussian array with unit row variances at two labels and zero covariance between those rows, compare the averaged inner product with a standard normal using a positive reference variance. Let `w` be the sum of squared column eigenvalues divided by the squared column count, `v` the reference, `0 < c ≤ min(1,w/v)` and `K` an upper bound on the absolute normalized weights. A Berry–Esseen constant `C` gives the uniform bound `64 C K + |w/v − 1|/(2c)`.

## Proof and sources

Use the [column rotation](P20-gaussian-array.md), the [weighted product approximation](P45-gaussian-gram-approximation.md), [CDF at a weak cutoff](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/CDF.lean#L84), and the [Gaussian change of scale](P44-gaussian-location-scale.md). The scale comparison can be used separately for any measurable statistic. See [the proofs](../../ELU/Asymptotics/NormalApproximation/NullGramCDF.lean).

## Checks

See the [example](../../examples/NullGramCDF.lean). Run `python3 scripts/check.py dev examples/NullGramCDF.lean`. Native proof. Development API. Independent review pending.
