# P45 · Normal approximation of weighted Gram entries

[Normal approximation](topics/normal.md) · [`BerryEsseen.weighted`](../../ELU/Asymptotics/NormalApproximation/WeightedBerryEsseen.lean)

## Scope

Take $d$ independent centered Gaussian columns with common row covariance $A$. For two coordinates with positive variances, average their products with deterministic weights $w_j$, dividing by $d$. Write $a,b$ for the variances, $c$ for the covariance and $W=\sum_j w_j^2>0$. The comparison law has mean $c\sum_j w_j/d$ and variance $(ab+c^2)W/d^2$. At every threshold the error for the closed two-sided tail is bounded by $128 C K$ where $C$ is the universal [Berry–Esseen constant](L4-berry-esseen.md) and $K$ bounds every $|w_j|/\sqrt W$. This includes coinciding row labels and signed weights.

## Proof blueprint

1. [WeightedBerryEsseen](../../ELU/Asymptotics/NormalApproximation/WeightedBerryEsseen.lean) sums the second and third moments after weighting. A common standardized third absolute moment bound $R$ and the inequality $\sum_j|w_j|^3\le K W^{3/2}$ give the CDF error $C R K$ by L4.
2. [GaussianGramApproximation](../../ELU/Probability/Gaussian/GramMatrices/Comparison/GaussianGramApproximation.lean) uses independent columns from [P20](P20-gaussian-array.md), the pair representation in [P27](P27-weighted-gram.md) and the centered variance and $R=64$ from [P43](P43-gaussian-product-third.md).
3. Center each summand. The divisor $d$ cancels in the standardized statistic. Apply [P44](P44-gaussian-location-scale.md) to restore the mean and variance and pass to the two closed tails by left limits.

## Checks

[Example](../../examples/GaussianGramApproximation.lean) applies the proved L4 endpoint to averages of squared standard normals in every positive dimension. Run `python3 scripts/check.py dev examples/GaussianGramApproximation.lean`. Native proof. Development API. Independent review pending.
