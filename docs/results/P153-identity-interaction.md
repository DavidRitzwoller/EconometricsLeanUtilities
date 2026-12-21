# P153 · Signed changes of even Gaussian events

[Gaussian chaos and covariance contractions](topics/chaos.md) · [`SignedComponents.events`](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/SignedEventChange.lean)

## Statement

Consider measurable events for two standard Gaussian vectors, with the second event invariant under negation. For a family of contractions and an explicit signed decomposition of their changes, the sum of the transfer differences after subtracting the component changes is bounded by the signed tensor cost times a common upper bound on the two event probabilities.

## Proof blueprint

[SignedEventChange](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/SignedEventChange.lean) applies the signed tensor change bound to the centered indicators. Symmetry removes the odd terms of the second indicator. The two centered norms are bounded by the square roots of the event probabilities, giving the common probability factor.

## Mathlib inputs

[finite sums of scalar multiples](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/Module/BigOperators.lean#L40)

## Example and review

The [example](../../examples/SignedEventChange.lean) takes the second event to be a two-sided exceedance of one coordinate. Run `python3 scripts/check.py dev examples/SignedEventChange.lean`.

Native proof. Development API. Independent review pending.
