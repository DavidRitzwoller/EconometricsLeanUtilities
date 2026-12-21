# P160 · Weighted four-row sums after centering

## Statement

[quadPart_positional_rate](../../ELU/Probability/PositionalRate.lean) bounds the distinct-label part of a fourth-order average. Suppose the four row weights arise from a vector summing to zero almost surely. Assume an integrable weighted summand and absolute weighted moments of degrees 1 through 3, bounded by U(m) Vᵐ. Given the two pointwise error bounds with coefficient C and a row-average envelope BV ≥ 1/n, the absolute average is at most C (40 B² U(1) + 26 B U(2) + U(3)) V³.

## Proof blueprint

[Subtract the positional sum](../../ELU/Probability/PositionalIntegral.lean) from the restricted integrand over all labels. Its unrestricted average is zero before integration. The error inside the selected set and the cost of subtracting the correction on the complement are both controlled by the same envelope. The positional terms require no separate measurability assumption. [Integrate the three monomials](../../ELU/Probability/QuadMoments.lean) and use [P159](P159-quad-rate.md).

## Sources

Native argument with the pinned Mathlib [finite-sum integral identity](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L247) and [integral comparison](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L687).

## Checks

See the [example](../../examples/PositionalRate.lean). Run `python3 scripts/check.py dev examples/PositionalRate.lean`. Native proof. Development API. Independent review pending.
