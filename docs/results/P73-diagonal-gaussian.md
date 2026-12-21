# P73 · Diagonal Gaussian likelihood and divergence

[Gaussian comparison and perturbations](topics/comparison.md) · [`diagonalLogRatio_mean`](../../ELU/Probability/Gaussian/Likelihood/DiagonalGaussian.lean)

## Statement and proof

For independent centered normal coordinates, change each strictly positive variance $v_i$ to $u_i>0$. [DiagonalGaussian](../../ELU/Probability/Gaussian/Likelihood/DiagonalGaussian.lean) identifies the covariance matrix and the joint density ratio. With reference variances equal to one, the expected log density ratio under the new law is
$$
\frac12\sum_i(u_i-1-\log u_i).
$$

1. Apply [P57](P57-gaussian-variance-sample.md) in each coordinate and multiply the densities. Integrate the finite sum of log density ratios, using the exact second moment for each term.
2. [LogVarianceGap](../../ELU/Analysis/Inequalities/LogVarianceGap.lean) shows that $x-1-\log x\le (x-1)^2$ for $x\ge 1/3$. The derivative of the difference of the right and left sides is $(2x-1)(x-1)/x$. Use [the mean value theorem](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Calculus/Deriv/MeanValue.lean#L121) on the intervals separated by $1/2$ and one. At $1/3$, apply [the bound on $\log 3$](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Complex/ExponentialBounds.lean#L106).

The scalar estimate gives the small-deviation case of [L8](L8-gaussian-tv.md). The example computes the divergence at variances one and two and checks the cutoff.

## Checks

See the [example](../../examples/DiagonalGaussian.lean). Run `python3 scripts/check.py dev examples/DiagonalGaussian.lean`. Native proof. Development API. Independent review pending.
