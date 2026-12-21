# P167 · Gaussian Gram matrix second moment

## Statement

Let `G` be the unnormalized row Gram matrix of a centered Gaussian array with row and column covariance factors `A` and `B`. The expectation of the matrix square is
`‖B‖²_F tr(A) A + (tr(B)² + ‖B‖²_F) A²`.
For a fixed map `P` whose complement is a contraction with squared Frobenius norm at most `r`, an operator bound `R` for `A` and nonnegative trace give a mean squared Frobenius error bound of
`9r (‖B‖²_F tr(A) R + (tr(B)² + ‖B‖²_F) R²)` for `P G Pᵀ − G`.

## Proof and sources

Use the [Gaussian array representation](P20-gaussian-array.md), [Wick pairings for products](P126-sample-correlation.md) and [the covariance identity](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Covariance.lean#L56). Summing the common row index gives the matrix square. Test the expected square against each row of the complement, apply the two operator bounds and use [the three-term expansion](P166-frobenius-projection.md). The argument does not invert either covariance.

## Declarations

[Second moment](../../ELU/Probability/GramSecondMoment.lean), [congruences](../../ELU/Probability/GramCongruence.lean), [projection error](../../ELU/Probability/GramProjection.lean).

## Checks

See the [example](../../examples/GramSecondMoment.lean). Run `python3 scripts/check.py dev examples/GramSecondMoment.lean`. Native proof. Development API. Independent review pending.
