# P69 · Conditional expectations and norms of pair averages

[Conditioning and independent inputs](topics/conditional.md) · [`lpNorm_pairAverage_uniform`](../../ELU/Probability/Conditional/PairAverage.lean)

## Statement and proof

[PairAverage](../../ELU/Probability/Conditional/PairAverage.lean) divides the sum over ordered pairs by the square of the size of the index set. Almost sure formulas for conditional means of integrable summands extend to the average. For any exponent at least one, the norm of the average is bounded by the average of the norms, provided every term belongs to the moment space.

1. Combine the indices into one product type. Apply [linearity of conditional expectation for finite sums and scalar multiples](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean#L304). Intersect the finitely many probability-one events.
2. Apply [Minkowski for finite sums](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Function/LpSeminorm/LpNorm.lean#L210) twice. For a common upper bound this removes both factors of the index count.
3. [PairAverageSupport](../../ELU/Probability/Conditional/PairAverageSupport.lean) gives a separate row bound on a nonempty index set. For a sparse array with diagonal norm at most $C$ and at most $s$ other terms of norm at most $B$ in each row, the average has norm at most $(C+sB)/n$.

The examples treat conditionally centered arrays and diagonal arrays with arbitrary dependence.

## Checks

See the [example](../../examples/PairAverage.lean). Run `python3 scripts/check.py dev examples/PairAverage.lean`. Native proof. Development API. Independent review pending.
