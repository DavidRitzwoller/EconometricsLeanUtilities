# P61 · Perturbation of a two-sided Gaussian Gram tail

[Gaussian comparison and perturbations](topics/comparison.md) · [`gaussianGramTail_remainder`](../../ELU/Probability/Gaussian/GramMatrices/Comparison/GaussianGramPerturbation.lean)

## Statement and proof

Write $H(a,r)$ for the closed two-sided tail of the weighted product statistic in [P53](P53-gaussian-gram-law.md), with scale $a$ and correlation $r$. Fix arbitrary weights and threshold. Use covariance $c=ar$ and let $\beta$ be the derivative in scale at $(1,0)$. If $|a-1|+|c|\le R\le1/2$, the absolute error in $H(a,c/a)-H(1,0)-(a-1)\beta$ is bounded by $1032R^2T^2(H(1,0)+e^{-L})\exp(16RT)$ for $T=\sqrt{dL}+L$ and $L\ge1$.

1. [GaussianPairRotation](../../ELU/Probability/Gaussian/GramMatrices/Comparison/GaussianPairRotation.lean) uses the sum and difference divided by $\sqrt 2$. Variances $a+c$ and $a-c$ give the desired Gaussian pair, including singular endpoints.
2. [GaussianGramRotation](../../ELU/Probability/Gaussian/GramMatrices/Comparison/GaussianGramRotation.lean) combines independent copies. The event compares the absolute weighted difference of squares divided by $2d$ to the threshold. It is invariant under swapping the two coordinates.
3. [GaussianGramScale](../../ELU/Probability/Gaussian/GramMatrices/Comparison/GaussianGramScale.lean) differentiates this symmetry. The sum of the two swapped directional scores recovers the scale derivative times the sum of the velocities.
4. [GaussianGramPerturbation](../../ELU/Probability/Gaussian/GramMatrices/Comparison/GaussianGramPerturbation.lean) applies [P60](P60-variance-transport.md) with relative speed $2R$. It also gives a first-order bound between two interior points from a lower bound on $a-|c|$ at both endpoints.

The example fixes scale at one. The linear term then vanishes exactly.

## Checks

See the [example](../../examples/GaussianGramPerturbation.lean). Run `python3 scripts/check.py dev examples/GaussianGramPerturbation.lean`. Native proof. Development API. Independent review pending.
