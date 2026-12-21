# P156 · Four single-entry corrections

## Statement

[PairBase.rectangle](../../ELU/Probability/PairRectangle.lean) bounds the difference between the rectangular change of a covariance of two row sign invariant events and the sum of four individual rectangular changes. Each individual change uses identity margins and retains one position of the cross block. The bound distinguishes the size of the original within-pair correlations, the size of the cross block and the sum of products at distinct positions. It applies to any two measurable events with the stated symmetry.

## Proof blueprint

1. Hold the margins fixed at their initial values and bound the discarded terms by [P154](P154-marginal-rectangle.md).
2. [Compare two cross blocks](../../ELU/Probability/PairIncrement.lean). For small initial within-pair correlations, replace the original margins by identity with the first order mixed bound from [P155](P155-single-rectangle.md). Apply the [signed insertion estimate](P153-identity-interaction.md). In the complementary case use the coarse cross estimate and the four single-entry bounds. The within-pair term absorbs the latter estimate.
3. Take two differences. The [envelope identity](../../ELU/Probability/PairEnvelope.lean) separates the interaction between distinct original entries from the displacement terms. At zero initial correlations the error bound consists of cubic and quartic terms.

## Sources

Native argument via the Gaussian chaos transfer in [P153](P153-identity-interaction.md). The ordered sums use the pinned [Mathlib product enumeration](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Fintype/BigOperators.lean#L274).

## Checks

See the [example](../../examples/PairRectangle.lean). Run `python3 scripts/check.py dev examples/PairRectangle.lean`. Native proof. Development API. Independent review pending.
