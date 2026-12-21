# P107 · Telescoping over finite product laws

[Resampling and finite populations](topics/resampling.md) · [`product_telescoping`](../../ELU/Probability/Resampling/ProductResampling.lean)

## Statement and proof blueprint

For each coordinate, assume that changing the law of its independent
draw alters the expected test by at most a, averaged over its independent
uniform label and with every other draw and label fixed. The product
experiment changes the expected test by at most the number of
coordinates times a.

[SwapCoordinate](../../ELU/Probability/Resampling/SwapCoordinate.lean) exchanges a
coordinate with a fresh value by an involution. Check the product of
the singleton masses after exchange. [ProductResampling](../../ELU/Probability/Resampling/ProductResampling.lean)
integrates the pointwise discrepancy and inducts over changed coordinates.
[LayerTelescoping](../../ELU/Probability/Resampling/LayerTelescoping.lean)
uses the involution again on the uniform labels.

## Sources

Native proof using pinned Mathlib
[product singleton mass](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Constructions/Pi.lean#L302),
[finite integrals](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Bochner/SumMeasure.lean#L209)
and [integrability on finite spaces](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Function/L1Space/Integrable.lean#L190).

## Checks

See the [example](../../examples/LayerTelescoping.lean). Run `python3 scripts/check.py dev examples/LayerTelescoping.lean`. Native proof. Development API. Independent review pending.
