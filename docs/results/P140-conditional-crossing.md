# P140 · Conditional covariance of changes in weighted selections

[Conditioning and independent inputs](topics/conditional.md) · [`conditional_selection_difference`](../../ELU/Probability/Conditional/ConditionalCrossing.lean)

## Statement

[conditional_selection_difference](../../ELU/Probability/Conditional/ConditionalCrossing.lean) freezes one of two independent inputs. The conditional covariance between two changes of weighted selections is the product of the weights times the covariance of the two indicator changes in the second input. Both endpoints use the same draw.

[eventDifferenceCov_le](../../ELU/Probability/Conditional/EventDifference.lean) bounds the absolute covariance by four times the probability that the first selection changes. [integral_sq_sub_conditional](../../ELU/Probability/Conditional/ConditionalDifference.lean) splits the mean squared difference into the squared norm of the difference of conditional means and the mean conditional variance.

## Proof blueprint

Apply [total variance](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/CondVar.lean#L141) to the difference and cancel the mean terms. Expand both products by linearity of conditional expectation, then use [the formula for a single pair](../../ELU/Probability/Conditional/ConditionalEventCovariance.lean) four times. A change in an intersection is contained in the symmetric difference of the changed inputs. Apply the [measure inequality](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Measure/Typeclasses/Finite.lean#L231) to the joint and marginal probabilities.

The derivation is internal. The example obtains the smaller of the two bounds by symmetry and adds the conditional mean and variance costs.

## Checks

See the [example](../../examples/ConditionalCrossing.lean). Run `python3 scripts/check.py dev examples/ConditionalCrossing.lean`. Native proof. Development API. Independent review pending.
