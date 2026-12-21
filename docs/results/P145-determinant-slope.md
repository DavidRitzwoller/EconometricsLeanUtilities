# P145 · Determinant changes and continuous inverse square roots

## Statement

[detSlope](../../ELU/Analysis/DeterminantSlope.lean) is the real-linear first variation of a complex determinant. [detSlope_change_le](../../ELU/Analysis/DeterminantBounds.lean) controls its change by the entrywise distance times the size of the direction. With dimension n and entry bound R at least one, a valid factor is n! n² Rⁿ. No inverse is used in these estimates.

[hasDerivWithinAt_inv_sq](../../ELU/Analysis/InverseSquareSlope.lean) differentiates any continuous choice f satisfying f² g = 1 on the domain. If the derivative of g is z times its value, the derivative of f is −zf/2. The endpoint version applies on a closed interval.

## Proof blueprint

Apply the [finite product rule](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Calculus/Deriv/Mul.lean#L366) to each term of the [permutation expansion](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L72). Apply [the product comparison](../../ELU/Analysis/ProductComparison.lean) to all unchanged factors. For the square root, factor a difference of squares and pass to the limit in the [slope](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Calculus/Deriv/Slope.lean#L67). The product rule adds the relative changes.

Internal derivation. The example combines the two logarithmic derivatives at a point of a closed segment.

## Checks

See the [example](../../examples/InverseSquareSlope.lean). Run `python3 scripts/check.py dev examples/InverseSquareSlope.lean`. Native proof. Development API. Independent review pending.
