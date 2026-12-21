# P78 · Exponential moments of clipped blocks

[Probability and moment inequalities](topics/inequalities.md) · [`weighted_block_moments`](../../ELU/Probability/Moments/BlockMoments.lean)

## Statement

For a weight $W$ and a finite nonempty block of increments $X_i$, keep $X_i$ when $|X_i|\le r$ and replace it by zero otherwise. Let $R$ be the largest absolute value after clipping. Suppose all finite moments exist, $\|W\|_2\le B$ and $\|X_i\|_{2m}\le Km$ for every positive integer $m$. Then
$$
E[|W|R^m]\le |I| B (Km)^m
$$
also holds at zero. For nonnegative $t,K,B$, a fixed integer $q\ge0$ and $2^qeKt\le 1/2$,
$$
E[|W| R^q \exp(tR)]\le 2(q+1)^q\exp(q)|I| B K^q.
$$

## Proof blueprint

1. [FiniteAbsMax](../../ELU/Algebra/FiniteSums/FiniteAbsMax.lean) uses [attainment of the maximum](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Order/ConditionallyCompleteLattice/Finset.lean#L178) to bound a power by the sum of the coordinate powers. [BlockClipping](../../ELU/Probability/Moments/BlockClipping.lean) also bounds the weighted integral of a signed error of size at most one that vanishes when no clipping occurs. The bound is the sum of the raw weighted moments divided by the corresponding positive cutoff power.
2. [BlockMoments](../../ELU/Probability/Moments/BlockMoments.lean) uses Cauchy–Schwarz at each order and the second moment norm for order zero.
3. [ShiftedMomentSeries](../../ELU/Analysis/Series/ShiftedMomentSeries.lean) uses $n+q\le(q+1)2^n$ and [the exponential bound on a factorial term](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Complex/Exponential.lean#L286). [WeightedShiftedExp](../../ELU/Analysis/Series/WeightedShiftedExp.lean) sums the geometric bound after shifting the moment sequence by $q$.

The example checks both cutoff endpoints and specializes the series to two dependent coordinates with constant weight.

## Checks

See the [example](../../examples/BlockMoments.lean). Run `python3 scripts/check.py dev examples/BlockMoments.lean`. Native proof. Development API. Independent review pending.
