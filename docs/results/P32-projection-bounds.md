# P32 · Projected covariance perturbations

[Regression and projections](topics/regression.md) · [`residual_congruence_sub`](../../ELU/Algebra/Projections/ProjectedCovariance.lean)

Let $A$ be symmetric with zero row sums, and let $P$ remove the intercept and the component along a centered regressor $x$. Suppose $N=x^Tx≥L>0$, $|x^TAx|≤CN$, and the two selected coordinates of $x$ and $Ax$ are bounded in absolute value by $r$ and $R$, respectively. The corresponding entry of $PAP^T-A$ is bounded in absolute value by $(2rR+Cr^2)/L$.

1. [ProjectedCovariance](../../ELU/Algebra/Projections/ProjectedCovariance.lean) uses [R2](R2-residual-projection.md) and the zero sums from [P31](P31-centered-covariance.md). The entry change equals $-(x_i(Ax)_j+(Ax)_ix_j)/N+(x^TAx)x_ix_j/N^2$.
2. [ProjectionBounds](../../ELU/Algebra/Projections/ProjectionBounds.lean) bounds the three terms separately. If each diagonal differs from one by at most $δ≤1/2$ and the off-diagonal has absolute value at most $δ$, the geometric mean of the diagonal is within $δ$ of one. The sum of this error and the absolute correlation is at most $3δ$.

The [example](../../examples/ProjectionBounds.lean) computes the covariance correction with three observations and applies the two-coordinate bound. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/ProjectionBounds.lean`.
