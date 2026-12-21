# Conditional Efron–Stein

[Resampling and finite populations](topics/resampling.md) · [`efronStein_conditional`](../../ELU/Probability/EfronStein.lean)

[ELU.efronStein_conditional](../../ELU/Probability/EfronStein.lean) takes a finite independent family X of measurable observations, a measurable real response Y = f(X) in L², and a set s of coordinates to replace. The marginal laws may differ. The measurable statistic T must reveal each coordinate outside s and be unchanged by replacing any single coordinate in s. Write Z = T(X).

    E[(Y − E[Y | Z])²] ≤ ½ Σᵢ∈s E[(Y − f(X⁽ⁱ⁾))²].

Each replacement uses coordinate i from a second independent vector on the product space. The [swap argument](../../ELU/Probability/Replacement.lean) bounds the energy of replacing the block by the sum of singleton energies. Factoring the conditional mean through Z leaves each singleton difference unchanged. Fubini and conditional orthogonality identify the centered block energy with twice the left side. The empty block gives zero.

This is the integrated first-order bound. The [two-coordinate example](../../examples/EfronStein.lean) conditions on the first observation. Development proof pending independent statement review.

## Third-order residuals

[ELU.efronStein_third](../../ELU/Probability/ThirdEfronStein.lean) uses the same finite independent family and a square-integrable measurable residual F. The active coordinates form a finite set s in a linearly ordered index type. For each subset u of s of size at most two, some conditioning information must reveal u and every inactive coordinate, with conditional mean of F equal to zero almost surely. If s contains at least two indices, `efronStein_third_of_pairs` needs only the pair conditions. For smaller sets the full hypothesis forces F to vanish almost surely.

    E[F²] ≤ (1/8) Σ_{j<k<l in s} E[(∇ⱼ∇ₖ∇ₗ F)²].

All eight evaluations use the same independent copy. [MixedReplacement](../../ELU/Probability/MixedReplacement.lean) proves the cross-moment identity for any list of distinct indices by swapping coordinates. Each difference contributes a factor of two. Three telescoping sums count every increasing triple once. The order in the Lean list `[l,k,j]` places j at the innermost difference. The bound is integrated over the observations, including the inactive coordinates. An application must still identify its residual, verify centering and justify replacing the residual by the original response inside the differences.

The [three-coordinate example](../../examples/ThirdEfronStein.lean) proves pair centering of a product of independent centered observations and reduces the sum to its only triple. The proofs are closed for the stated scope. Independent statement review remains pending.
