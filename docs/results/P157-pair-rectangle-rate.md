# P157 · Summable bounds for two Gaussian pairs

## Statement

[pairRectangleBound_le](../../ELU/Probability/PairRectangleRate.lean) bounds the error from [P156](P156-pair-rectangle.md) by a constant times d e ((q + e)(m + e) + i). Here d is the positive column count, e ≤ 1 bounds entrywise perturbations, q ≤ 4 is the absolute sum of the cross block, m bounds the two original marginal displacements from identity and i is the sum of ordered products at different cross positions. The constant depends only on the noise variance and the cross ray extension.

## Proof blueprint

Bound the normalized noise term for two rows by 96 times the square root of the column count times the relative displacement. Substitute the exact shifted interaction identity. In the [scalar estimate](../../ELU/Algebra/RectangleRate.lean) retain one factor of q + 4e in the quadratic term and bound the other by eight. Combine all terms with the same summable polynomial.

## Sources

Native bound. The square-root inequalities use the pinned [Mathlib real square root](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Real/Sqrt.lean#L232).

## Checks

See the [example](../../examples/PairRectangleRate.lean). Run `python3 scripts/check.py dev examples/PairRectangleRate.lean`. Native proof. Development API. Independent review pending.
