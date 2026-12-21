# P123 · Regret bounds from calibrated finite scores

[Estimation and selection](topics/selection.md) · [`calibrated_regret_order`](../../ELU/Statistics/Selection/CalibratedRegret.lean)

## Statement and proof blueprint

[CalibratedChoice](../../ELU/Statistics/Selection/CalibratedChoice.lean) compares
the largest maximizing index for a score with the largest minimizer
of absolute bias. Write u for the target, b for bias, and σ for a
nonnegative scale. Suppose b ≤ e, cσ−e ≤ u+b−score everywhere and
u+b−score ≤ a at the bias optimizer. The excess absolute bias plus
c times the selected scale is at most 3e+a. This follows by bounding
|b| by 2e−b at the selected index, using |b| ≥ −b at the optimizer,
then applying the maximizing inequality.

If a loss lies between absolute bias and absolute bias plus D(σ+e),
its excess above its own minimum is at most 3e+a+D((3e+a)/c+e).
Normalize both comparisons by the positive target.
[CalibratedRegret](../../ELU/Statistics/Selection/CalibratedRegret.lean)
gives the two stochastic orders when these conditions hold on events
of arbitrarily high probability with e = a = uKr. The constants may
depend on the confidence level. The rate r is deterministic.

## Sources

Native comparison using the greatest-index rules from [P119](P119-finite-optimizer.md)
and event bounds from [P122](P122-stochastic-order.md).

## Checks

See the [example](../../examples/CalibratedRegret.lean). Run `python3 scripts/check.py dev examples/CalibratedRegret.lean`. Native proof. Development API. Independent review pending.
