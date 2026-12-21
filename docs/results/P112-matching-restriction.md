# P112 · Deleting rows and taking Gaussian marginals

[Finite sums, matrices and inequalities](topics/support.md) · [`shiftedArrayLaw_restrict_real`](../../ELU/Probability/Gaussian/Arrays/ShiftedRestriction.lean)

## Statement

For an embedding of $n$ labels into $N\le n+1$ labels, let a square matrix have unit diagonal and each row and column sum equal to $a$. Its principal submatrix has total $n+(2n-N)(a-1)$. Restricting a shifted Gaussian array to selected rows gives the law with restricted covariance and the same column shifts.

## Proof blueprint

[PrincipalDeletion](../../ELU/Algebra/Matrices/PrincipalDeletion.lean) splits the matrix at the image of the embedding. The complementary block is empty or a single diagonal entry. [ShiftedRestriction](../../ELU/Probability/Gaussian/Arrays/ShiftedRestriction.lean) composes the row selection with the shift map and applies the Gaussian marginal law.

## Mathlib inputs

[complementary sums](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L188) · [sets of size at most one](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Finset/Card.lean#L739)

## Example and review

The [example](../../examples/ShiftedRestriction.lean) ignores the first row of a shifted Gaussian observation. Run `python3 scripts/check.py dev examples/ShiftedRestriction.lean`.

Native proof. Development API. Independent review pending.
