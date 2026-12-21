# P30 · Lower tails of Gaussian norms and coordinate tails

[Probability and moment inequalities](topics/inequalities.md) · [`GaussianArray.norm_lower_tail`](../../ELU/Probability/Gaussian/Concentration/GaussianNormTail.lean)

Let $X$ be a centered Gaussian column with covariance $A$. If every eigenvalue is at most $C>0$, then the probability that the squared Euclidean norm is at most half the trace is bounded above by $exp(-tr(A)/(16C))$. Singular matrices are allowed. A centered Gaussian coordinate with variance at most $C$ has two-sided upper tail bounded by $2exp(-x^2/(2C))$ at each $x≥0$.

1. [GaussianSquareTail](../../ELU/Probability/Gaussian/Concentration/GaussianSquareTail.lean) scales the Gaussian square integral in [P24](P24-gaussian-product-mgf.md). For $t≥0$ and variance $a$, the exponential moment at $-t$ equals $(1+2ta)^{-1/2}$. Apply $log(1+x)≥x-x^2/2$ on the positive half-line.
2. [IndependentSquares](../../ELU/Probability/Gaussian/Concentration/IndependentSquares.lean) adds the cumulants. The sum of squared variances is at most $C$ times their sum. [Mathlib's exponential Markov inequality](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Basic.lean#L454-L476) with $t=1/(4C)$ gives the claimed exponent.
3. [GaussianNormTail](../../ELU/Probability/Gaussian/Concentration/GaussianNormTail.lean) rotates a column of a [Gaussian array](P20-gaussian-array.md) to independent coordinates, preserving squared length and giving the eigenvalues as variances.
4. [GaussianCoordinateTail](../../ELU/Probability/Gaussian/Concentration/GaussianCoordinateTail.lean) bounds the standard Gaussian density above the threshold by the density translated to the threshold times $exp(-x^2/2)$. Integration, symmetry and scaling give the absolute bound. The proof uses [Mathlib's density integral](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Distributions/Gaussian/Real.lean#L243-L253).

The [example](../../examples/GaussianNormTail.lean) uses a column with two identical Gaussian coordinates and checks both estimates. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/GaussianNormTail.lean`.
