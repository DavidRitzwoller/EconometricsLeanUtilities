# P166 · Frobenius error of a projection

[Regression and projections](topics/regression.md) · [`sum_sq_congruence_sub`](../../ELU/Algebra/Projections/FrobeniusProjection.lean)

## Statement

For a symmetric matrix `A` and a contraction `D`, the squared Frobenius distance from `(I−D) A (I−D)ᵀ` to `A` is at most nine times the squared Frobenius norm of `D A`. The complement of the residual map for a centered nonzero regressor is a symmetric idempotent with squared Frobenius norm two. For a positive semidefinite matrix, a uniform bound on absolute row sums bounds its Euclidean operator norm.

## Proof and sources

Expand the congruence, use [right multiplication by a contraction](P74-gaussian-array-comparison.md) and sum the scalar three-term inequality. A row of a congruence is controlled by [Cauchy–Schwarz](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean#L167) through [EuclideanBound](P82-tensor-transfer.md). The [residual weights](R2-residual-projection.md) give the action on the two orthogonal directions. Summing the diagonal identifies the squared norm. For the operator estimate, bound each bilinear summand by a weighted average of two squares and use symmetry.

## Declarations

[Row sums](../../ELU/Algebra/Projections/AbsoluteRowBound.lean), [Frobenius projection](../../ELU/Algebra/Projections/FrobeniusProjection.lean), [regression complement](../../ELU/Algebra/Projections/ResidualComplement.lean).

## Checks

See the [example](../../examples/ResidualComplement.lean). Run `python3 scripts/check.py dev examples/ResidualComplement.lean`. Native proof. Development API. Independent review pending.
