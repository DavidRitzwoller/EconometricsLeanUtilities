# P77 · Measurability and range of Gaussian event covariances

[Gaussian vectors and arrays](topics/arrays.md) · [`measurable_weightedGramCov`](../../ELU/Probability/Gaussian/Arrays/GaussianArrayParameter.lean)

## Statement and proof

[GaussianArrayParameter](../../ELU/Probability/Gaussian/Arrays/GaussianArrayParameter.lean) proves measurability of probabilities of fixed measurable events for a finite sample of independent Gaussian vectors whose common positive semidefinite covariance has measurable entries. This includes singular matrices.

1. Restrict to the cone of positive semidefinite matrices. The [positive square root is continuous there](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/Isometric.lean#L63). Compose each entry with the measurable parameter.
2. Apply the root to independent standard normals. Use [measurability of section probabilities](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Measure/Prod.lean#L101) for both Gram events and their intersection.
3. [EventCovarianceRange](../../ELU/Probability/Distributions/EventCovarianceRange.lean) bounds the absolute covariance by both the first event's probability and its complement's probability. Use [the union and intersection identity](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Measure/Real.lean#L259). Hence a change between any two laws has magnitude at most one.

The example lets a variance equal the square of a real parameter.

## Checks

See the [example](../../examples/GaussianArrayParameter.lean). Run `python3 scripts/check.py dev examples/GaussianArrayParameter.lean`. Native proof. Development API. Independent review pending.
