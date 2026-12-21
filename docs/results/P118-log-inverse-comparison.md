# P118 · Logarithms of inverse scales

## Statement and proof blueprint

[LogInverseComparison](../../ELU/Analysis/LogInverseComparison.lean)
proves that v² log(1/v) ≤ w² log(1/w) for 0 < v ≤ w ≤ exp(−1).
Apply the logarithm-over-argument comparison to the reciprocals
and multiply by the other factor. This gives the same convergence
to zero under any eventually nonnegative multiplier when w tends
to zero and the larger product tends to zero. In the opposite
direction c/n ≤ v with c > 0 and 1/c ≤ n gives 1/v ≤ n² and
hence log(1/v) ≤ 2 log n.

## Sources

Native comparisons using Mathlib's [log_div_self_antitoneOn](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/SpecialFunctions/Log/Monotone.lean#L45).

## Checks

See the [example](../../examples/LogInverseComparison.lean). Run `python3 scripts/check.py dev examples/LogInverseComparison.lean`. Native proof. Development API. Independent review pending.
