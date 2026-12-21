# P50 · Even moments of normalized Gaussian linear forms

[Gaussian moments and quadratic forms](topics/gaussian-moments.md) · [`GaussianVector.normalized_linear_moment`](../../ELU/Probability/Gaussian/Moments/NormalizedGaussian.lean)

## Statement and proof

Let $X$ be a centered Gaussian vector with covariance $A$. Suppose $P$ is a symmetric projection of positive trace $m$, $AP=A$, and $z^T A z ≥ c ‖Pz‖^2$ with $c>0$. For $U=X/‖X‖$, any $v$ and integer $q≥0$, [GaussianVector.normalized_linear_moment](../../ELU/Probability/Gaussian/Moments/NormalizedGaussian.lean) bounds $E[(v^T U)^{2q}]$ by $(2q v^T A v/(mc))^q$.

1. The symmetric [square root](../../ELU/Algebra/Projections/ProjectedSquareRoot.lean) $B$ satisfies $BP=B$. Use the [positive matrix square root](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Matrix/Order.lean) and test the squared length of $B(P-I)z$.
2. Represent $X$ in law as $BZ$ with $Z$ standard. The squared linear form in the normalized vector is bounded by the corresponding form along $Bv$ in the direction of $PZ$, divided by $c$.
3. Apply [L6](L6-muirhead-direction.md), [bounding each factor](../../ELU/Probability/Gaussian/Moments/DirectionMomentBound.lean) by $2q/m$. Use $PB=B$ to reduce the quadratic form to $v^T A v$.

## Checks

The [example](../../examples/NormalizedGaussian.lean) bounds a normalized sum of two coordinates in dimension eight. Run `python3 scripts/check.py dev examples/NormalizedGaussian.lean`. Native proof using L6. Development API. Independent review pending.
