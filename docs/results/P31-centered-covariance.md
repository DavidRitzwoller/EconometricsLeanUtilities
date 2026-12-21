# P31 · Trace, spectral and coordinate bounds after centering

[Regression and projections](topics/regression.md) · [`centering_eigenvalue_le`](../../ELU/Algebra/Projections/CenteredCovariance.lean)

Let $A$ be a real symmetric covariance matrix and $H$ the orthogonal projection that subtracts the empirical mean. Set $M=HAH^T$. Each entry of $M-A$ is the grand mean of $A$ less the corresponding row and column means. The loss of trace is the sum of all entries divided by the dimension. If each absolute row sum of $A$ is at most $C$, then every eigenvalue of $M$ is at most $C$ and $(M^3)_{ii}≤C^2M_{ii}$.

1. [CenteredQuadratic](../../ELU/Algebra/Projections/CenteredQuadratic.lean) uses $2|x_ix_j|≤x_i^2+x_j^2$ and symmetry to bound a quadratic form. The squared norm lost by subtracting the mean is nonnegative, so centering preserves the bound.
2. [CenteredCovariance](../../ELU/Algebra/Projections/CenteredCovariance.lean) gives the entry formula, vanishing row sums and trace by [cyclicity](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/LinearAlgebra/Matrix/Trace.lean#L171-L181) and idempotence. Apply [P28](P28-residual-scales.md) to pass from the quadratic bound to eigenvalues.
3. [SpectralCubic](../../ELU/Algebra/Projections/SpectralCubic.lean) expands the quadratic form in the orthogonal basis from [P20](P20-gaussian-array.md). Replacing a vector by its matrix product multiplies each squared coefficient by the squared eigenvalue. Testing at a coordinate vector yields the diagonal bound.

The [example](../../examples/CenteredCovariance.lean) gives the exact trace and off-diagonal entries after centering independent unit-variance coordinates. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/CenteredCovariance.lean`.
