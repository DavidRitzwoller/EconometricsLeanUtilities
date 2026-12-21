# P16 · Sample means and centered covariances

[Regression and projections](topics/regression.md) · [`variance_sampleMean`](../../ELU/Statistics/Regression/SampleMean.lean)

[SampleMean](../../ELU/Statistics/Regression/SampleMean.lean) uses the finite averages and centered vectors of [Centering](../../ELU/Algebra/Centering.lean). No independence, common mean, or nonsingularity condition is imposed.

## Contract and proof

For each exponent in the extended nonnegative reals and any measure, if every coordinate belongs to the corresponding $L^p$ space, so do the empirical mean and every empirically centered coordinate. This follows by closure under finite sums, real scaling, and subtraction.

For square-integrable columns $X,Y$ of the same length $n$ on a probability space, the covariance of the two empirical means equals the sum of all ordered cross-covariances divided by $n^2$. Setting $Y=X$ yields the variance of the mean. By expanding both subtractions, we obtain
$$
\operatorname{Cov}(X_i-\bar X,Y_j-\bar Y)
=\operatorname{Cov}(X_i,Y_j)
-\frac1n\sum_k\big(\operatorname{Cov}(X_i,Y_k)+\operatorname{Cov}(X_k,Y_j)\big)
+\frac{1}{n^2}\sum_{k,l}\operatorname{Cov}(X_k,Y_l).
$$
The mean of an empty vector is zero by the division convention. The entrywise formula requires actual indices.

## Provenance and review

These native identities apply [Mathlib's covariance identities](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Covariance.lean#L150-L257). The [example](../../examples/SampleMean.lean) uses perfectly dependent Gaussian observations. The mean retains the full variance and the centered covariance vanishes.

Proofs written by Codex. Independent human review pending. The focused command is `python3 scripts/check.py dev ELU.Statistics.Regression.SampleMean examples/SampleMean.lean`.
