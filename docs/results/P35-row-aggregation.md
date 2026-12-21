# P35 · Row bounds for finite signed sums

[Finite sums, matrices and inequalities](topics/support.md) · [`abs_double_sum_le_of_sparse`](../../ELU/Algebra/FiniteSums/RowAggregation.lean)

Consider a real array over finite row and column sets. An absolute row sum at most $B$ implies a bound by the row count times $B$ on the absolute total. Multiplying each weight by an entry of absolute value at most $C$ multiplies that bound by $C$. Alternatively, suppose each row of a square reference array has at most $s$ nonzero entries away from the diagonal. An array vanishing at its zeros with entries bounded by $B$ in absolute value has total absolute sum at most the row count times $(s+1)B$.

[RowAggregation](../../ELU/Algebra/FiniteSums/RowAggregation.lean) uses [the finite triangle inequality](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/Order/BigOperators/Group/Finset.lean#L374-L377) twice. For the sparse bound, insert the distinguished diagonal index into the off-diagonal support. The [insertion inequality](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Finset/Card.lean#L109-L115) bounds the cardinality and all omitted terms vanish. No symmetry is needed.

The [example](../../examples/RowAggregation.lean) permits arbitrary signed errors on a three-entry diagonal and no off-diagonal entries. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/RowAggregation.lean`.
