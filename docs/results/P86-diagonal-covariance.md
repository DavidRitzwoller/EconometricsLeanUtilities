# P86 · Gaussian event derivatives in diagonal coordinates

[Gaussian comparison and perturbations](topics/comparison.md) · [`diagonalCov_remainder`](../../ELU/Probability/Gaussian/Perturbation/Derivatives/DiagonalCovariance.lean)

## Statement

Under independent centered normal coordinates, let $u_i(t)$ be affine variances with slope $p_i$. Suppose that $u_i(t)>0$, $|p_i/u_i(t)|\le M$ and $\Pr_t(A)\le q$ on $[0,1]$. For any measurable events $A,B$, write $F(t)$ for the covariance of their indicators. If $L\ge1$ and $e^{-L}\le q$, then [diagonalCov_remainder](../../ELU/Probability/Gaussian/Perturbation/Derivatives/DiagonalCovariance.lean) gives
$$
 |F(1)-F(0)-F'(0)|\le374M^2(\sqrt{NL}+L)^2q,
$$
where $N$ counts the coordinates. The derivative differentiates each of the three probabilities using the likelihood score.

## Proof

1. [Change the variances](../../ELU/Probability/Gaussian/Perturbation/Derivatives/DiagonalChi.lean) using [P73](P73-diagonal-gaussian.md). This gives the local moment generating function bound for sums of standardized centered squares with weights of absolute value at most one.
2. [Compute the score](../../ELU/Probability/Gaussian/Perturbation/Derivatives/DiagonalScore.lean) and its derivative. On a neighborhood of each point, [bound the likelihood ratio and score](../../ELU/Probability/Gaussian/Perturbation/Derivatives/DiagonalEnvelope.lean) by a fixed integrable exponential times a polynomial. [Differentiate under the integral](../../ELU/Probability/Gaussian/Perturbation/Derivatives/DiagonalDerivative.lean) by [Mathlib's dominated derivative theorem](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Calculus/ParametricIntegral.lean#L572). The [second derivative](../../ELU/Probability/Gaussian/Perturbation/Derivatives/DiagonalEvent.lean) follows from the moving-integral product rule of [P59](P59-variance-event.md).
3. [Normalize the relative changes](../../ELU/Probability/Gaussian/Perturbation/Derivatives/DiagonalScale.lean) and apply [P58](P58-quadratic-event-moment.md) on the event. The [integral bounds](../../ELU/Probability/Gaussian/Perturbation/Derivatives/DiagonalBounds.lean) apply to every measurable cutoff. Use the envelope for $A$ and $A\cap B$, and the unit bound for $B$. The second derivative of the covariance is bounded by the sum of three terms with coefficient $82$ and two with coefficient $64$. Integrate the derivative bound twice.

The example considers two overlapping product thresholds with three unequal variance changes.

## Checks

See the [example](../../examples/DiagonalCovariance.lean). Run `python3 scripts/check.py dev examples/DiagonalCovariance.lean`. Native proof. Development API. Independent review pending.
