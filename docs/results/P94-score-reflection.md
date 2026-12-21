# P94 · Diagonal score coefficients under a row reflection

## Statement

Consider the first order expansion in [P93](P93-marginal-variation.md). Suppose the left marginal covariance of the shared Gaussian array is a multiple of the identity on two rows, the cross block has only one potentially nonzero entry, and the left event is invariant under row signs. Then the [left score contribution](../../ELU/Probability/ScoreComponents.lean) in a symmetric direction $H$ equals the sum of $H_{ii}$ times the contributions of the diagonal matrix units. The same result holds on the right with the corresponding hypotheses.

## Proof

1. [Reverse the unused row](../../ELU/Probability/PairSign.lean) in both the shared array and the independent noise. The two covariance matrices and the event are preserved.
2. [Change variables in the score integral](../../ELU/Probability/ScoreReflection.lean) using the [integral under a mapped measure](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Bochner/Set.lean#L555). An off-diagonal score changes sign.
3. The [paired covariance](../../ELU/Probability/PairedReflection.lean) is its own negative, hence zero. Split the remaining direction into the two diagonal units and apply linearity.

## Checks

See the [example](../../examples/ScoreComponents.lean). Run `python3 scripts/check.py dev examples/ScoreComponents.lean`. Native proof. Development API. Independent review pending.
