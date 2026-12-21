# P26 · Representation of centered Gaussian pairs

[Gaussian vectors and arrays](topics/arrays.md) · [`GaussianPair`](../../ELU/Probability/Gaussian/Arrays/GaussianPair.lean)

Let $(X,Y)$ be centered jointly Gaussian with variances $a,b$ and covariance $c$. For $a,b>0$, put $ψ=√a√b$ and $ρ=c/ψ$. If $Z,W$ are independent standard normals, the pair has the distribution of $(√aZ,√b(ρZ+√{1-ρ^2}W))$. The standardized product $(XY/ψ-ρ)/√{1+ρ^2}$ has the law in [P24](P24-gaussian-product-mgf.md). At zero marginal variance the unscaled product vanishes almost surely.

1. [GaussianPair](../../ELU/Probability/Gaussian/Arrays/GaussianPair.lean) computes the mean and variance of every linear functional. [Mathlib's Gaussian image formula](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Distributions/Gaussian/HasGaussianLaw/Basic.lean#L80-L87) and uniqueness of the characteristic function identify the pair. A nonnegative residual variance gives $|ρ|≤1$.
2. [GaussianPairProduct](../../ELU/Probability/Gaussian/Arrays/GaussianPairProduct.lean) computes the covariance after the lower triangular transformation of two independent standard normals. Equality of the pair laws gives equality of the standardized product laws by measurable composition. The singular cases use the same transformation when $|ρ|=1$ and constancy of a zero-variance variable when $ψ=0$.

The [example](../../examples/GaussianPair.lean) treats perfect negative correlation with unequal marginal variances and a zero marginal variance. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/GaussianPair.lean`.
