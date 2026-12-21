# P120 · Monotone scores and signed tails

[Estimation and selection](topics/selection.md) · [`signed_tail_monotone`](../../ELU/Statistics/Selection/SignedTails.lean)

## Statement and proof blueprint

[SignedTails](../../ELU/Statistics/Selection/SignedTails.lean) assigns real weights
to finitely many nonnegative levels. Suppose the sum of weights at
levels at least t lies in [0,B] for every t ≥ 0. For every increasing
score F starting at zero and bounded above by one, the sum of the
weights times the scores belongs to [0,B] as well.

Truncate the score at consecutive levels a and t. The difference in
the two sums is F(t)−F(a) times the signed upper tail at t. Induction
from zero gives an upper bound B F(t) and lower bound zero. The sum
of all levels caps the sample and removes the truncation.

## Sources

Native finite summation using [Finset.induction_on_max](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Finset/Max.lean#L338).

## Checks

See the [example](../../examples/SignedTails.lean). Run `python3 scripts/check.py dev examples/SignedTails.lean`. Native proof. Development API. Independent review pending.
