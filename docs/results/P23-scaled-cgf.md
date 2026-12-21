# P23 · Scaled cumulants and exponential tilting

[Large and moderate deviations](topics/deviations.md) · [`ScaledCgf.tilt_interval`](../../ELU/Asymptotics/ModerateDeviations/ScaledCgf.lean)

[ExponentialTilt](../../ELU/Asymptotics/ModerateDeviations/ExponentialTilt.lean) uses [Mathlib's tilted measure](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Measure/Tilted.lean#L237-L251). At a tilt with finite exponential moment the log moment generating function of the tilted law is the shifted original function less its value at the tilt. On an event with bounded likelihood ratio, the tilted probability bounds the original probability from below. The bound includes positivity before taking logarithms.

[ScaledCgf](../../ELU/Asymptotics/ModerateDeviations/ScaledCgf.lean) packages a diverging speed, eventual exponential integrability at each fixed parameter, and pointwise convergence of the normalized cumulant. All three properties are preserved under exponential tilting at a fixed scaled parameter. Strict supporting inequalities give vanishing tail probabilities by [Chernoff bounds](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Basic.lean#L464-L478). With two such inequalities at least half the tilted mass eventually lies between the specified endpoints. The index filter, sample spaces and measures may vary.

The [examples](../../examples/ScaledCgf.lean) compute the log moment function of a tilted normal law and check the scaled cumulant assumptions for Gaussian laws with vanishing variance. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/ScaledCgf.lean`.
