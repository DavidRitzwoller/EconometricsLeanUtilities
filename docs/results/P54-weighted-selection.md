# P54 · Conditioning weighted selection events

[Conditioning and independent inputs](topics/conditional.md) · [`condExp_weighted_indicator`](../../ELU/Probability/Conditional/WeightedSelection.lean)

## Statement and proof

[WeightedSelection](../../ELU/Probability/Conditional/WeightedSelection.lean) treats a measurable event in a pair of independent observations and an integrable real weight measurable in the first observation. Its weighted indicator has conditional mean equal to the weight times the probability of the section with the first observation fixed. An integrated signed difference of two rules admits the same substitution.

1. Use [P6](P6-conditional-law.md) on the product of the weight and an indicator. Identify the inner integral under the second marginal using the preimage of the section.
2. Apply the [tower property](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean) and linearity. Each weighted indicator is integrable by domination. No restriction on the probabilities of sections is required.

## Checks

The [example](../../examples/WeightedSelection.lean) compares a threshold on one observation with a threshold on the sum of two. Run `python3 scripts/check.py dev examples/WeightedSelection.lean`. Native proof. Development API. Independent review pending.
