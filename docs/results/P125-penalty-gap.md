# P125 · Coercivity of a contrast penalty

## Statement and proof blueprint

[PenaltyGap](../../ELU/Analysis/PenaltyGap.lean) proves that for
x ≤ KS with S ≥ 0, the difference √(x²+cS²)−x is at least
(√(K²+c)−K)S. The coefficient is strictly positive for c > 0.
Squaring the proposed comparison gives the result using the
quadratic equation for the coefficient.

[PenaltyCalibration](../../ELU/Analysis/PenaltyCalibration.lean)
applies [P124](P124-weighted-rms.md). A change of center costs its
absolute size. A shortfall in squared spread costs the square root
of the positive part. If these errors and the reference error total
at most half the gap plus e, the penalized score retains at least
half the gap less e. Transfer the lower and upper bounds by paying
the centered observation change and the absolute penalty change.

## Sources

Native proof using [Mathlib's square root comparison](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Real/Sqrt.lean#L232).

## Checks

See the [example](../../examples/PenaltyGap.lean). Run `python3 scripts/check.py dev examples/PenaltyGap.lean`. Native proof. Development API. Independent review pending.
