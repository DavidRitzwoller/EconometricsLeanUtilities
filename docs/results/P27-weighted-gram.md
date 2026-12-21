# P27 · Moderate deviations of Gaussian Gram averages

[Large and moderate deviations](topics/deviations.md) · [`moderateTails_gram`](../../ELU/Asymptotics/ModerateDeviations/WeightedGramModerate.lean)

For $d$ independent centered Gaussian columns $G_j$ with common covariance $A$, consider $X=d^{-1}∑_j w_j G_{ji}G_{jk}$. The weights are deterministic and may be signed. Set $ψ=√{A_{ii}}√{A_{kk}}$ and $ρ=A_{ik}/ψ$. Subtract $ψρ∑_j w_j/d$ and divide by $ψ√{1+ρ^2}√{∑_j w_j^2}/d$. If both variances and the sum of squared weights are eventually positive and $|w_j|/√{∑_r w_r^2}≤K/√d$ with common $K$, both log tails of this standardized variable are asymptotic to $-u^2/2$ whenever $u$ diverges and $u/√d$ tends to zero.

1. [WeightedGram](../../ELU/Probability/Gaussian/GramMatrices/WeightedGram.lean) extracts the two coordinates from a [Gaussian array](P20-gaussian-array.md) and obtains independent products by measurable composition. Distributing the finite sums converts the standardized statistic to a weighted sum of standardized products.
2. [WeightedGramModerate](../../ELU/Asymptotics/ModerateDeviations/WeightedGramModerate.lean) applies [P26](P26-gaussian-pair.md) to each column and [P25](P25-weighted-moderate.md) to the sum. Arbitrary index filters allow all covariance entries, coordinates, dimensions, and thresholds to vary.

The [example](../../examples/WeightedGram.lean) proves both moderate deviations for the sample second moment of independent standard normal variables with explicit center and scale. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/WeightedGram.lean`.
