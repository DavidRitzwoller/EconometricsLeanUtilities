# P116 · Convergence of the matching experiment comparison

## Statement and proof blueprint

[MatchingAmplitude](../../ELU/Probability/MatchingAmplitude.lean)
takes θ = c min(1/√d,1/s). The aggregate sθ equals c min(s/√d,1).
For 0 < c ≤ 1/32 this satisfies both normalized likelihood bounds
at noise level 1/2, since √(8(d+1)) ≤ 4√d. The key estimate for
the first term in the event distance uses sθ ≤ 1 and θ√d ≤ 1,
which imply (sθ)²(d+1) ≤ 2s√d. Also Nn ≤ 4(N−1)² for N ≥ n ≥ 2.

[MatchingConvergence](../../ELU/Probability/MatchingConvergence.lean)
therefore bounds the first term by 2√(8s√d/n). When s, d and n
diverge with s√d/n tending to zero, the remaining terms vanish by
[P115](P115-logarithmic-order.md) and the inverse power of d+1.
The resulting event distance is eventually at most 1/4 for every
N ≥ n, with a common choice of order and amplitude.

## Sources

Native proof for the [P111 comparison](P111-matching-distance.md).
Uses [multiplication through a minimum](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/Order/Ring/Unbundled/Basic.lean#L451)
and [the polynomial growth limit](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Order/Filter/AtTopBot/Ring.lean#L43).

## Checks

See the [example](../../examples/MatchingConvergence.lean). Run `python3 scripts/check.py dev examples/MatchingConvergence.lean`. Native proof. Development API. Independent review pending.
