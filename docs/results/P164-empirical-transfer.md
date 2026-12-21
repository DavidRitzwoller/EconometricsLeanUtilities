# P164 · Empirical CDF transfer by mean square error

[Empirical distributions and quantiles](topics/empirical.md) · [`tendsto_empiricalCDF_of_mse`](../../ELU/Statistics/EmpiricalDistributions/EmpiricalTransfer.lean)

## Statement

[empiricalCDF_limit](../../ELU/Statistics/EmpiricalDistributions/EmpiricalMoments.lean) gives a probability limit for the empirical CDF of a perturbed family at each continuity point of the original limiting distribution. The mean of the original empirical CDF must converge and its variance must tend to zero at every fixed normalized threshold. The expected mean square difference must be negligible relative to the squared scale.

## Proof blueprint

* Apply the [moment criteria](../../ELU/Statistics/EmpiricalDistributions/ProbabilityMoment.lean) to the original CDF and to the normalized mean square error, using the probability filter of [P162](P162-probability-log.md).
* For each observation, a discrepancy of the threshold indicators requires proximity to the threshold or a large change. Sum [both one-sided comparisons](../../ELU/Statistics/EmpiricalDistributions/EmpiricalComparison.lean) with the squared change divided by the squared shift.
* [Trap the limit](../../ELU/Statistics/EmpiricalDistributions/EmpiricalTransfer.lean) at a continuity point between values at smaller and larger arguments. The comparison uses no independence assumptions.

## Sources

Native argument using the moment bounds of [P122](P122-stochastic-order.md) and the pinned [Mathlib order criterion](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Topology/Order/Basic.lean#L141) for convergence.

## Checks

See the [example](../../examples/EmpiricalTransfer.lean). Run `python3 scripts/check.py dev examples/EmpiricalTransfer.lean`. Native proof. Development API. Independent review pending.
