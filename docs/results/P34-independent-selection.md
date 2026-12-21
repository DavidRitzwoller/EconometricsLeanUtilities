# P34 · Independent selection and selected product moments

[Conditioning and independent inputs](topics/conditional.md) · [`GaussianArray.selected_product`](../../ELU/Probability/Conditional/ArrayProducts.lean)

Let $X$ and $Y$ be independent. Suppose $X$ is almost everywhere measurable, $Y$ and the real function $f$ are measurable, and $S$ is measurable. The integral of $f(X)$ on the event $Y∈S$ factors into its full integral and the measure of the event. If $f(X)$ is integrable, replacing this event by any measurable event $T$ adds the integral of $f(X)$ times the signed difference of the two indicators. The events can overlap and either can have measure zero.

[IndependentSelection](../../ELU/Probability/Conditional/IndependentSelection.lean) applies [Mathlib's integration formula for independent functions](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Independence/Integration.lean#L382-L388) and [the integral of an indicator](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Bochner/Set.lean#L534-L536). Linearity for two integrable restrictions proves the signed correction.

[ArrayProducts](../../ELU/Probability/Conditional/ArrayProducts.lean) specializes to products of two coordinates in a column of a centered Gaussian array. The two coordinates may coincide. The [covariance formula](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Covariance.lean#L56-L60) evaluates the mean and square integrability of each coordinate gives integrability of its product with another. Only independence between the chosen column and the comparison variable is required.

The [examples](../../examples/IndependentSelection.lean) compare selection by a sum to selection by its second summand under a product law, then compute the correction for a truncated squared Gaussian entry. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/IndependentSelection.lean`.
