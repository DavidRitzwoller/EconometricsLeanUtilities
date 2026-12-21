# P36 · Uniform bound for a squared logarithm

[Finite sums, matrices and inequalities](topics/support.md) · [`eventually_rpow_log_sq_le`](../../ELU/Analysis/Inequalities/LogSquareBound.lean)

Write $L=\log(1/v)$ with $0<v\le 1$. For all sufficiently large real $d$, simultaneously for every such $v$ and every real $a\ge 1$,
$$
v^a L^2 \le d v^a L + 1/\sqrt{d}.
$$

[LogSquareBound](../../ELU/Analysis/Inequalities/LogSquareBound.lean) splits at $L=d$. For $L\le d$ one factor can be replaced by $d$. For $L\ge d\ge 2$, compare $v^a$ with $v$, then square [Mathlib's monotonicity comparison](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/SpecialFunctions/Log/Monotone.lean#L76-L79) at $e^d$ and $1/v$. This gives the finite bound $d^2 e^{-d}$. The [exponential limit for a cubic polynomial](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/SpecialFunctions/Exp.lean#L280-L282) then gives the claimed remainder.

The [examples](../../examples/LogSquareBound.lean) treat an exponentially small baseline and all baselines at power one with integer dimension. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/LogSquareBound.lean`.
