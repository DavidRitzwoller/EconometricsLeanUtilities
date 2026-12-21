# P79 · Sums over two ordered pairs

[Finite sums, matrices and inequalities](topics/support.md) · [`quadPart_threeRows`](../../ELU/Algebra/FiniteSums/SharedPairSum.lean)

## Statement and proof

[QuadAverage](../../ELU/Algebra/FiniteSums/QuadAverage.lean) sums a real function over four ordered indices and divides by the fourth power of the cardinality. [QuadPartition](../../ELU/Algebra/FiniteSums/QuadPartition.lean) keeps this denominator when restricting the sum. Repeated indices fall into disjoint classes according to whether a pair is diagonal, two off-diagonal pairs agree up to reversal, or exactly one row is shared.

1. Split the indicator of the restriction into disjoint indicators. For two equal or reversed off-diagonal pairs, symmetry in the second pair gives twice the sum over the first pair.
2. [SharedPairSum](../../ELU/Algebra/FiniteSums/SharedPairSum.lean) exchanges the indices of each pair and interchanges pairs using finite sum commutation. With symmetry in both pairs the sum for exactly one shared row is four times the sum of $f(i,j,i,l)$ over ordered distinct triples, divided by the same fourth power.

The example checks the equal-pair count for every finite set and the absence of a shared-row triple on a two-element set.

## Checks

See the [example](../../examples/QuadPartition.lean). Run `python3 scripts/check.py dev examples/QuadPartition.lean`. Native proof. Development API. Independent review pending.
