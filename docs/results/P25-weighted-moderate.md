# P25 · Moderate deviations of weighted products

[Large and moderate deviations](topics/deviations.md) · [`moderateTails_weighted`](../../ELU/Asymptotics/ModerateDeviations/ModerateTails.lean)

For independent real variables with the common local bound $|\log E\exp(tX_j)-t^2/2|≤C|t|^3$ and finite exponential moments for $|t|≤r$, let $S=\sum_j w_jX_j$ with $\sum_j w_j^2=1$. Allow the variables, number of terms, weights, and probability law to vary along a filter. If $u$ tends to infinity and $u\max_j |w_j|$ tends to zero, each tail at $u$ and $-u$ is eventually positive. Each log probability divided by $u^2$ tends to $-1/2$.

1. [CubicCgf](../../ELU/Asymptotics/ModerateDeviations/CubicCgf.lean) sums the cumulants by [Mathlib's independent moment formula](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Basic.lean#L366-L401) and bounds the absolute cubed weight sum by the largest absolute weight.
2. [ModerateCgf](../../ELU/Asymptotics/ModerateDeviations/ModerateCgf.lean) substitutes $tu$ and divides by $u^2$. The error is bounded by $C|t|^3 u\max_j|w_j|$ for each fixed $t$ eventually.
3. [ModerateTails](../../ELU/Asymptotics/ModerateDeviations/ModerateTails.lean) applies the [Gärtner–Ellis specialization](L3-gartner-ellis.md) to $S/u$ at speed $u^2$. Measurable versions preserve the probabilities at every level.
4. [GaussianProductModerate](../../ELU/Asymptotics/ModerateDeviations/GaussianProductModerate.lean) uses [P24](P24-gaussian-product-mgf.md) with arbitrary correlations in the closed unit interval in absolute value. Normalization uses the actual Euclidean length of the weight vector. A common bound $K/\sqrt d$ on normalized absolute weights suffices for $u=o(\sqrt d)$. The application may use an arbitrary filter encoding uniformity or take the direct form on the product of independent Gaussian pairs.

The [example](../../examples/GaussianProductModerate.lean) uses $n^4$ equally weighted products at level $n$ with arbitrary varying correlation, including an empty initial row. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/GaussianProductModerate.lean`.
