# P151 · Weighted cancellation over distinct triples

[Finite sums, matrices and inequalities](topics/support.md) · [`weighted_triple_cancellation`](../../ELU/Algebra/FiniteSums/WeightedTriple.lean)

## Statement

Let $A$ have unit diagonal and absolute row sums at most $D$. An unrestricted correction bounded by $P$ sums to zero. When the error on distinct triples is bounded by $P$ times the three-entry mass plus $Q$, the absolute sum over distinct triples is at most $3n^2DP+n^3Q$, under the nonnegativity hypotheses in [WeightedTriple](../../ELU/Algebra/FiniteSums/WeightedTriple.lean).

## Proof blueprint

[WeightedTriple](../../ELU/Algebra/FiniteSums/WeightedTriple.lean) extends by zero and subtracts the correction on all triples. On a repeated triple at least one of the three entries is a diagonal entry. Sum the resulting absolute bound one index at a time.

## Mathlib inputs

[finite triangle inequality](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/Order/BigOperators/Group/Finset.lean#L374)

## Example and review

The [example](../../examples/WeightedTriple.lean) uses a product of centered weights as the zero-sum correction. Run `python3 scripts/check.py dev examples/WeightedTriple.lean`.

Native proof. Development API. Independent review pending.
