# P24 · Exponential moments of a Gaussian product

[Large and moderate deviations](topics/deviations.md) · [`cgf_standardizedProduct`](../../ELU/Probability/Gaussian/Moments/GaussianProductMGF.lean)

Let $Z,W$ be independent standard real Gaussians. Write $P=Z(ρZ+\sqrt{1-ρ^2}W)$ with $|ρ|≤1$ and $X=(P-ρ)/\sqrt{1+ρ^2}$. [GaussianProductMGF](../../ELU/Probability/Gaussian/Moments/GaussianProductMGF.lean) proves, for $u=t/\sqrt{1+ρ^2}$ and positive logarithm argument,
$$
\log E\exp(tX)=-ρu-\tfrac12\log(1-2ρu-(1-ρ^2)u^2).
$$
The proof conditions on $Z$, applies the [Gaussian moment formula](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Distributions/Gaussian/Real.lean#L490-L507) to $W$, then integrates the resulting exponential of a square. The theorem checks integrability before interchanging integrals.

[LogQuadratic](../../ELU/Analysis/Inequalities/LogQuadratic.lean) applies the [logarithm Taylor remainder](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean#L222-L224) to the quadratic perturbation, including both cross terms. [GaussianProductExpansion](../../ELU/Probability/Gaussian/Moments/GaussianProductExpansion.lean) gives
$$
|\log E\exp(tX)-t^2/2|≤56|t|^3
$$
on $|t|≤1/4$. This explicit bound holds up to and including $ρ=±1$. The [examples](../../examples/GaussianProductMGF.lean) test correlation zero and both singular endpoints. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/GaussianProductMGF.lean`.
