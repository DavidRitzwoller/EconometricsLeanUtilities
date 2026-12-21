# P151 · Weighted cancellation over distinct triples

## Statement and proof blueprint

[weighted_triple_cancellation](../../ELU/Algebra/WeightedTriple.lean) controls a sum over distinct triples by 3 n² D P + n³ Q. The unrestricted correction sums to zero and is bounded by P in absolute value. The approximation error on distinct triples is bounded by P times the sum of three absolute entries plus Q. D bounds each absolute row sum, and diagonal entries equal one.

Extend the summand by zero and subtract the unrestricted correction. On repeated triples the sum of the three absolute entries is at least one. Apply the [finite triangle inequality](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/Order/BigOperators/Group/Finset.lean#L374) and sum by rows. For two products with a shared first row, [sharedTriple_close](../../ELU/Probability/SharedTriple.lean) checks that the same triple weight controls the four-coordinate distance required by [P150](P150-shared-gram-transfer.md). Internal derivation. The example uses a centered vector and a correction depending on the repeated index.

## Checks

See the [example](../../examples/WeightedTriple.lean). Run `python3 scripts/check.py dev examples/WeightedTriple.lean`. Native proof. Development API. Independent review pending.
