# P161 · Distinct rows in a weighted Gram comparison

## Statement

[gram_four_rate](../../ELU/Probability/GramFourRate.lean) controls the part on four distinct labels of a weighted covariance change for two pairs of thresholded Gram entries. Given the absolute row-sum bound nBV with BV ≥ 1/n, a common positive covariance lower bound, centered row weights, and the three local moment bounds of [P160](P160-positional-rate.md), the absolute value is bounded by a constant times d V³. The constant is explicit in the spectral bound, B and the moment coefficients. The transform and loads may depend on the sample.

## Proof blueprint

1. [Restrict to four rows](../../ELU/Probability/LocalGram.lean). Retain a [single-entry correction](../../ELU/Probability/ClippedGramEntry.lean) only for distinct labels and when both local loads are at most c/192.
2. On the small-load event apply [P158](P158-gram-pair-rectangle.md). On the complement use the bound of four for each of five rectangles and absorb the exceptional event into the cube of the load. For repeated labels only off-diagonal corrections need to be counted. See [GramCompletion](../../ELU/Probability/GramCompletion.lean).
3. Use [one bound](../../ELU/Probability/GramFourBound.lean) in the three cases and apply P160 to the centered weights.

## Sources

Native finite difference proof using [P158](P158-gram-pair-rectangle.md) and [P160](P160-positional-rate.md). The principal submatrix argument uses the pinned [Mathlib positive semidefinite matrix API](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/LinearAlgebra/Matrix/PosDef.lean#L87).

## Checks

See the [example](../../examples/GramFourRate.lean). Run `python3 scripts/check.py dev examples/GramFourRate.lean`. Native proof. Development API. Independent review pending.
