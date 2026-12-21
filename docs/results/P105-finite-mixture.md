# P105 · Finite mixtures under common randomization

[Resampling and finite populations](topics/resampling.md) · [`layer_average_compare`](../../ELU/Probability/Distributions/MixtureComparison.lean)

## Statement and proof blueprint

[FiniteMixture](../../ELU/Probability/Distributions/FiniteMixture.lean) gives a
probability measure for a finite family of laws weighted by a PMF.
A uniform outer label and an independent finite draw give a nested
mixture. Its integrals and event probabilities are the averages of the
component integrals and probabilities.
[MixtureComparison](../../ELU/Probability/Distributions/MixtureComparison.lean)
integrates any pointwise bound on the difference of these averages over
a common random input.

## Sources

Native proof by finite additivity and the triangle inequality. Pinned
Mathlib supplies [finite sums of measures](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L1043),
[scalar multiplication](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L1063),
[finite integrability](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Function/L1Space/Integrable.lean#L335)
and the [integral norm bound](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L1015).

## Checks

See the [example](../../examples/FiniteMixture.lean). Run `python3 scripts/check.py dev examples/FiniteMixture.lean`. Native proof. Development API. Independent review pending.
