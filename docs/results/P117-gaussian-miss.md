# P117 · Gaussian false negatives and logarithmic thresholds

[Large and moderate deviations](topics/deviations.md) · [`gaussianReal_log_tail`](../../ELU/Asymptotics/Rates/GaussianMiss.lean)

## Statement and proof blueprint

[GaussianMiss](../../ELU/Asymptotics/Rates/GaussianMiss.lean) treats a Gaussian
with mean u and variance bounded by C > 0. At threshold δ ≥ 0
the miss event has strict inequality. For 2δ ≤ |u| a miss forces a
centered deviation of size at least |u|/2, so its probability is at
most 2 exp(−u²/(8C)). For a smaller signal its absolute size is
bounded by 2δ. Combining the two gives a bound 2δ + 4√C for the
absolute signal times the miss probability. The proof uses
x ≤ exp(x²/2) at x = |u|/(2√C).

For zero mean and positive variance v, a threshold at least
(3/4)√(2ηv log(1/a)) gives a selection probability at most
a^(η/2) if log(1/a) ≥ 16 log(2)/η and η > 0. The slack in the
exponent absorbs the factor two.

## Sources

Native proof using [gaussian_abs_tail](../../ELU/Probability/Gaussian/Concentration/GaussianCoordinateTail.lean#L66)
and Mathlib's [Gaussian translation](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Distributions/Gaussian/Real.lean#L370)
and [variance identity](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Distributions/Gaussian/Real.lean#L572).

## Checks

See the [example](../../examples/GaussianMiss.lean). Run `python3 scripts/check.py dev examples/GaussianMiss.lean`. Native proof. Development API. Independent review pending.
