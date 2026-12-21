# P114 · Minimax relative error for matching covariances

## Statement and proof blueprint

[MatchingMinimax](../../ELU/Probability/MatchingMinimax.lean)
bounds the minimax relative root mean squared error for estimating
the variance of the sample average by sθ/(64 L²) from below.
The data consist of independent Gaussian columns with arbitrary means
and common covariance given by s weighted matching layers. The weights
range over the degree L Lobatto grid. The ambient size N may equal n
or n + 1. The hypotheses include the likelihood bounds of
[P112](P112-matching-restriction.md), matching distance at most 1/4
and 16 L⁴/s at most 1/8.

Use the two probability laws from [P99](P99-matched-moments.md).
Apply [P113](P113-label-testing.md) to the exact variance,
whose intercept is 1/n and whose slope in the empirical average
is (2n−N)θs/n² by P112. This slope lies between sθ/(2n) and 1/n
for n ≥ 2 and sθ < 1. All event comparisons are for the observed
array. The prior on the means is used solely in the lower bound.

## Sources

Native composition of [restrictedMatchingPrior_event](../../ELU/Probability/RestrictedExperiment.lean)
with the testing result above. The dimension comparison uses
[Mathlib's finite cardinality inequality](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Fintype/Card.lean#L242).

## Checks

See the [example](../../examples/MatchingMinimax.lean). Run `python3 scripts/check.py dev examples/MatchingMinimax.lean`. Native proof. Development API. Independent review pending.
