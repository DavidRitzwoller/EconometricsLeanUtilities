# P103 · Test bounds from Wick series

[Gaussian chaos and covariance contractions](topics/chaos.md) · [`total_series_bound`](../../ELU/Probability/Gaussian/Chaos/TotalSeries.lean)

## Statement and proof blueprint

Suppose a series of real linear forms gives the difference of two
integrals on every Wick exponential. Assume the exponentials are in
L² under both laws and every such series, whenever convergent on a
white-noise L² input f, has sum bounded in magnitude by r‖f‖.
[WickSeries](../../ELU/Probability/Gaussian/Chaos/WickSeries.lean) proves the
same bound on the difference of integrals for every f in all three
L² spaces. For r ≥ 0 it bounds the discrepancy on each measurable
event by r.

Use the sum of the laws as the common dominating measure.
[DominatedL2](../../ELU/Probability/Gaussian/Chaos/DominatedL2.lean) gives continuous
restrictions to each L² space and continuous integral functionals.
The Wick exponentials are total under the sum measure by
[exponential totality](../../ELU/Probability/Gaussian/Chaos/ExponentialTotal.lean).
[TotalSeries](../../ELU/Probability/Gaussian/Chaos/TotalSeries.lean) sums on finite
linear combinations, then passes the norm inequality to the closure.
The event case uses an indicator of white L² norm at most one.

## Sources

Native argument. Pinned Mathlib provides the
[measure comparison](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Function/LpSeminorm/Basic.lean#L880)
and [MemLp transfer](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Function/LpSeminorm/Basic.lean#L905),
along with the [addition](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L150)
and [scalar multiplication](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L569)
identities.

## Checks

See the [example](../../examples/WickSeries.lean). Run `python3 scripts/check.py dev examples/WickSeries.lean`. Native proof. Development API. Independent review pending.
