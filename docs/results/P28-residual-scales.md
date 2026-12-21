# P28 · Spectral and scale bounds for residual covariance

[Regression and projections](topics/regression.md) · [`principal_sum_sq_bounds`](../../ELU/Algebra/Matrices/ResidualScales.lean)

Let a real symmetric correlation matrix have quadratic form between $c$ and $C$ on the unit sphere, with $0<c≤C$. Write $D$ for its lower right block of size $d$, $v$ for the off-diagonal part of its first row and $R=D-vv^T$. Then $‖v‖^2≤C^2$, the trace of $R$ is $d-‖v‖^2$, and the absolute difference in squared Frobenius norms of $R$ and $D$ is at most $2C^3+C^4$. The normalized absolute eigenvalues of $R$ are bounded by $(C/c)/√d$.

1. [SpectralBounds](../../ELU/Algebra/Matrices/SpectralBounds.lean) uses [Mathlib's unit eigenvectors and Rayleigh identity](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Matrix/Spectrum.lean#L146-L157). Orthogonal diagonalization preserves squared length and the trace of the square. Applying the operator bound to a coordinate vector bounds the squared row length.
2. [ResidualScales](../../ELU/Algebra/Matrices/ResidualScales.lean) expands the squared Frobenius norm directly. The correction is $-2v^TDv+‖v‖^4$. Extend vectors by an initial zero to bound the principal block. Its squared Frobenius norm lies between $dc^2$ and $dC^2$.
3. [WeightBounds](../../ELU/Algebra/Matrices/WeightBounds.lean) proves bounds for the normalized weights and the sum of weights. Apply them with the [Schur complement bounds](P21-gaussian-contrasts.md) and the eigenvalue bounds above. The relative error in the square root is bounded by the relative error in the squared norm by factoring a difference of squares.

The [example](../../examples/ResidualScales.lean) computes the squared Frobenius norm and trace loss for two variables with correlation $1/2$. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/ResidualScales.lean`.
