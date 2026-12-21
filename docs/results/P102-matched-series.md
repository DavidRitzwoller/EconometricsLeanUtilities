# P102 · Exponential series with matching higher moments

[Statistical decision theory](topics/decision.md) · [`MatchedMoments.series_bound`](../../ELU/Analysis/Series/MatchedSeries.lean)

## Statement

For two laws on [0,1] with mean gap 1/L² and equal moments of
orders 2 through L, let c₁ have magnitude at most br. Suppose
|cⱼ| ≤ sʲr at other orders and |t|s ≤ 1/2 with s,r nonnegative.
If the series with terms tʲ times the signed moment times cⱼ
sums to a, then |a| ≤ (|t|b/L² + 2⁻ᴸ)r. This includes finite mixtures
of the exponential of t times two independent random variables.

## Proof blueprint and sources

[GeometricGap](../../ELU/Analysis/Series/GeometricGap.lean) removes the first
L+1 terms and bounds both signs of the tail by the geometric series.
[MatchedSeries](../../ELU/Analysis/Series/MatchedSeries.lean) cancels
the zeroth and matched moments and bounds each remaining higher
moment difference by one. [MixedLaplaceSeries](../../ELU/Analysis/Series/MixedLaplaceSeries.lean)
expands the exponential and averages each order separately.

Native proof using [P99](P99-matched-moments.md) and pinned Mathlib
[series shifts](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Topology/Algebra/InfiniteSum/NatInt.lean#L231),
[geometric sum](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/SpecificLimits/Basic.lean#L334),
[exponential series](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Normed/Algebra/Exponential.lean#L643)
and [finite PMF integration](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/ProbabilityMassFunction/Integrals.lean#L48).

## Checks

See the [example](../../examples/MatchedSeries.lean). Run `python3 scripts/check.py dev examples/MatchedSeries.lean`. Native proof. Development API. Independent review pending.
