# P113 · Testing affine means with auxiliary labels

[Statistical decision theory](topics/decision.md) · [`MatchedMoments.label_relative`](../../ELU/Statistics/Decision/LabelTesting.lean)

## Statement and proof

[LabelTesting](../../ELU/Statistics/Decision/LabelTesting.lean) proves
`MatchedMoments.label_lower` for a target equal to a positive intercept
plus a positive slope times the sample average of s independent draws
in [0,1]. The two priors use common uniform labels and an arbitrary
independent auxiliary law. The data may depend on all parameters.
The only comparison required of the mixture laws is a bound α on
the difference in probabilities of every measurable event.

Apply [P99](P99-matched-moments.md) and lift both good events through the projection
to the draw vector. [Mathlib's measureReal_preimage](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Dynamics/Ergodic/MeasurePreserving.lean#L151)
preserves these probabilities. Multiplication by the slope gives
the target separation at one quarter of the mean gap. The target
never exceeds intercept plus slope. Apply the two-prior relative
risk inequality from P98 with exceptional probability 16 L⁴/s
on each side. The uniform corollary `label_relative` takes p = 1/16
when α ≤ 1/4, 16 L⁴/s ≤ 1/8 and slope ≤ intercept. This yields
a lower bound of the ratio of slope to intercept divided by 32 L².

## Checks

See the [example](../../examples/LabelTesting.lean). Run `python3 scripts/check.py dev examples/LabelTesting.lean`. Native proof. Development API. Independent review pending.
