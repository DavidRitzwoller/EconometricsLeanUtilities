# P51 · Products, powers and real moment norms

[Probability and moment inequalities](topics/inequalities.md) · [`lpNorm_max_le`](../../ELU/Probability/Moments/MaximumMoment.lean)

## Statement and proof

[MomentNorm](../../ELU/Probability/Moments/MomentNorm.lean) identifies a positive integer power of the real moment norm with the corresponding absolute moment. For square integrable $X$, $Y$ with all finite moments, and $q≥1$ integral, $E[|X| |Y|^q] ≤ ‖X‖_2 ‖Y‖_{2q}^q$ on a finite measure space.

1. Use [Mathlib real moment norms](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Function/LpSeminorm/LpNorm.lean) and cancel the reciprocal power. Apply Cauchy–Schwarz to the weight and the power.
2. Use [Hölder’s inequality](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Function/LpSeminorm/CompareExp.lean) and Minkowski’s inequality for the [sum of three products](../../ELU/Probability/Moments/ThreeProductBound.lean). Include measurability and integrability when transferring the bound. The same triangle inequality bounds the [maximum](../../ELU/Probability/Moments/MaximumMoment.lean) by the sum of the norms.
3. For two centered [Gaussian coordinates](../../ELU/Probability/Gaussian/Moments/GaussianProductNorm.lean) with variances bounded by $K$, the second moment norm of the product is at most $√3 K$ by [P43](P43-gaussian-product-third.md). Repeated coordinates are allowed.

## Checks

The [weighted example](../../examples/MomentNorm.lean) uses a shared variable in both factors. The [Gaussian example](../../examples/ResidualMoment.lean) repeats a coordinate. Run `python3 scripts/check.py dev examples/MomentNorm.lean examples/ResidualMoment.lean`. Native proof. Development API. Independent review pending.
