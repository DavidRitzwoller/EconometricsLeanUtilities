# P159 · Completing the ordered four-row sum

## Statement

[quadAverage_positional](../../ELU/Algebra/PositionalSum.lean) gives exact cancellation over ordered quadruples of centered weights, for any sum of four functions of two indicated positions. [quadAverage_moment_rate](../../ELU/Algebra/QuadRate.lean) controls the error in the average. For nonnegative symmetric entries with row averages bounded by b ≥ 1/n, the [linear and quadratic coefficients](../../ELU/Algebra/QuadRemainder.lean) have averages bounded by 40 b² and 26 b.

## Proof blueprint

1. The row label outside a positional term sums out by centering. Keeping only quadruples with distinct labels requires accounting for repeated completions.
2. After fixing two different labels there are [at most five possible equalities](../../ELU/Algebra/RepeatedCompletion.lean) giving repetitions. Each has n completions. Sum this count against the off-diagonal weights for each position.
3. Combine the [within and cross averages](../../ELU/Algebra/WithinCross.lean) with [P97](P97-cross-interaction.md). Apply the resulting coefficients to the first three powers of the local perturbation.

## Sources

Native finite sum calculation using [P96](P96-sparse-cross-sums.md) and the pinned [Mathlib product enumeration](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Fintype/BigOperators.lean#L274).

## Checks

See the [example](../../examples/QuadRate.lean). Run `python3 scripts/check.py dev examples/QuadRate.lean`. Native proof. Development API. Independent review pending.
