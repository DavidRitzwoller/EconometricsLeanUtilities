# P43 · Gaussian products and third absolute moments

[Gaussian moments and quadratic forms](topics/gaussian-moments.md) · [`GaussianPair.product_centered_third`](../../ELU/Probability/Gaussian/Moments/GaussianProductThird.lean)

## Scope

For a centered Gaussian pair with variances $a,b$ and covariance $c$, the product has mean $c$ and variance $v=ab+c^2$. The centered product has third absolute moment at most $64(\sqrt v)^3$. Both conclusions include singular laws.

## Proof blueprint

1. [GaussianMoments](../../ELU/Probability/Gaussian/Moments/GaussianMoments.lean) specializes the [Isserlis recursion](L5-isserlis.md) to four coordinates and to the two-step recursion for scalar moments. A centered Gaussian of variance $a$ has sixth moment $15a^3$.
2. [GaussianPairMoments](../../ELU/Probability/Gaussian/Moments/GaussianPairMoments.lean) pairs the four positions in the squared product. The two cross terms each give $c^2$. Subtract the squared mean.
3. [ProductThirdMoment](../../ELU/Probability/Gaussian/Moments/ProductThirdMoment.lean) applies [Mathlib Hölder at exponents 2 and 2](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean) to the cubes. It also proves the inequality $|x-y|^3\le 4(|x|^3+|y|^3)$ and integrates it.
4. [GaussianProductThird](../../ELU/Probability/Gaussian/Moments/GaussianProductThird.lean) gets $15(\sqrt{ab})^3$ before centering. Both $\sqrt{ab}$ and $|c|$ are bounded by $\sqrt v$.

## Checks

[Example](../../examples/GaussianProductThird.lean) covers unequal variances, arbitrary correlation in the closed unit interval, and the exact scalar sixth moment. Run `python3 scripts/check.py dev examples/GaussianProductThird.lean`. Native proof. Development API. Independent review pending.
