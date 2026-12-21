# P122 · Stochastic order on varying sample spaces

[Convergence and stochastic order](topics/convergence.md) · [`isBigOp_of_second`](../../ELU/Asymptotics/StochasticOrder/StochasticMoment.lean)

## Statement and proof blueprint

[EventBound](../../ELU/Asymptotics/StochasticOrder/EventBound.lean) bounds the outer
probability of failing a predicate on every sufficiently late row.
[StochasticOrder](../../ELU/Asymptotics/StochasticOrder/StochasticOrder.lean) defines
`IsBigOp` by the usual quantifiers. For each ε > 0 choose K > 0
so that the outer probability of |X| > K |a| is eventually at most ε.
Variables and sample spaces may vary with the row. The resulting
bounds for measurable variables are ordinary probability statements.

Combine events by adding failure probabilities. A finite family has
a common constant by taking the maximum after dividing ε by its
cardinality. In particular, a data-dependent index preserves a common
order. Products require no independence. [StochasticMoment](../../ELU/Asymptotics/StochasticOrder/StochasticMoment.lean)
applies Markov's inequality to the absolute value or the square when
the deterministic rate is eventually positive. See also the
[second moment example](../../examples/StochasticMoment.lean).

## Sources

Native proof using Mathlib's [finite union bound](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Measure/Real.lean#L159)
and [integral form of Markov's inequality](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L1185).

## Checks

See the [example](../../examples/StochasticOrder.lean). Run `python3 scripts/check.py dev examples/StochasticOrder.lean`. Native proof. Development API. Independent review pending.
