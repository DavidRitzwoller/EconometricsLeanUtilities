# P97 · Interaction sums for a two by two cross block

## Statement

Let $w$ be a symmetric nonnegative array on $n>0$ labels with row sums at most $nB$. For each two ordered pairs, form the products of their four cross entries at distinct positions in the two by two block. The average sum of the twelve ordered products over all $n^4$ quadruples is at most $12B^2$.

## Proof

1. [Separate the six unordered products](../../ELU/Algebra/QuadInteraction.lean) and double their sum. A common additive perturbation $t$ contributes $6t$ times the sum of the four entries plus $12t^2$. The square of their sum is also bounded by four times their sum of squares by [Cauchy–Schwarz](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/Order/Chebyshev.lean#L143).
2. [Sum each product](../../ELU/Algebra/InteractionAverage.lean) over the two column labels. The bound follows from two row sums, including the case of a shared row. Symmetry gives the same bound for a shared column.

## Checks

See the [example](../../examples/InteractionAverage.lean). Run `python3 scripts/check.py dev examples/InteractionAverage.lean`. Native proof. Development API. Independent review pending.
