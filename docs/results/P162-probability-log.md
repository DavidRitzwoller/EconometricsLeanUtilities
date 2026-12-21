# P162 · Log ratios under probabilistic comparison

[Convergence and stochastic order](topics/convergence.md) · [`probability_log_inv_ratio`](../../ELU/Asymptotics/StochasticOrder/ProbabilityLog.lean)

## Statement

[probability_log_inv_ratio](../../ELU/Asymptotics/StochasticOrder/ProbabilityLog.lean) proves convergence of the ratio of the logarithms of two reciprocals in probability when the positive benchmark tends to zero and the observation belongs to a fixed multiplicative interval around it with probability tending to one. Only the benchmark must diverge on the logarithmic scale of its reciprocal. The random variable can take arbitrary values outside the comparison event.

## Proof blueprint

The [probability filter](../../ELU/Asymptotics/StochasticOrder/ProbabilityFilter.lean) allows arbitrary index filters and varying sample spaces. It recovers the natural-number filter of [P2](P2-conditional-transfer.md) and the usual tail definition for real observations. On the comparison event the [logarithmic bounds](../../ELU/Asymptotics/Rates/ComparableLog.lean) differ from one by constants divided by a diverging logarithm.

## Sources

Native argument. The bridge to the original array filter uses the pinned [Mathlib real conversion at zero](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Topology/Instances/ENNReal/Lemmas.lean#L549).

## Checks

See the [example](../../examples/ProbabilityLog.lean). Run `python3 scripts/check.py dev examples/ProbabilityLog.lean`. Native proof. Development API. Independent review pending.
