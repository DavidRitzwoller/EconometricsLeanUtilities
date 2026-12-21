# P96 · Cross weights and sparse completions of ordered pairs

## Statement

On $n>0$ labels let a symmetric real array have at most $s$ nonzero off-diagonal entries per row, with $s\ge1$. Call a quadruple admissible if the four labels are distinct and the two within-pair entries are zero. Let $w$ be nonnegative with total weight at most $n^2 B$.

Suppose an array on quadruples is bounded in magnitude on the excluded set by the [sum of the four cross weights](../../ELU/Algebra/QuadCross.lean), with equal-label cross weights set to zero. The [excluded sum](../../ELU/Algebra/SparseCrossRate.lean) on any subset of the excluded set, divided by $n^4$, has absolute value at most $36Bs/n$. If the unrestricted sum is zero, the same bound holds for the sum over the admissible set.

## Proof

1. For a cross position with distinct labels [count the excluded completions](../../ELU/Algebra/SparseCompletion.lean). Five possible coincidences cost at most $5n$. The two support restrictions cost at most $2n(s+1)$.
2. [Sum over the four positions](../../ELU/Algebra/ExcludedCross.lean) by symmetry. Use $5+2(s+1)\le9s$.
3. An unrestricted weighted product of centered entries [sums to zero](../../ELU/Algebra/QuadCancellation.lean) when one label does not affect its coefficient. For integrable arrays this [passes through expectation](../../ELU/Probability/QuadIntegral.lean) by [linearity of finite sums under the integral](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean).

## Checks

See the [example](../../examples/SparseCrossRate.lean). Run `python3 scripts/check.py dev examples/SparseCrossRate.lean`. Native proof. Development API. Independent review pending.
