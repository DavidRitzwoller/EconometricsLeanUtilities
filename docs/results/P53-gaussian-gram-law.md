# P53 · Exact weighted Gaussian Gram laws

[Gaussian vectors and arrays](topics/arrays.md) · [`GaussianArray.gram_identDistrib`](../../ELU/Probability/Gaussian/GramMatrices/GaussianGramLaw.lean)

## Statement and proof

For independent columns $G_j$ with a common centered Gaussian law of covariance $A$, [GaussianArray.gram_identDistrib](../../ELU/Probability/Gaussian/GramMatrices/GaussianGramLaw.lean) identifies the law of the weighted average of $G_{ji} G_{jk}$ with
$$
\frac{a}{d}\sum_j w_j Z_j(rZ_j+\sqrt{1-r^2}W_j).
$$
Here $a=\sqrt{A_{ii}A_{kk}}$, $r=A_{ik}/a$ with value zero at zero scale, and the pairs are independent standard Gaussian coordinates. The weights are arbitrary real numbers.

1. Use [P26](P26-gaussian-pair.md) when both variances are positive. In the degenerate case one factor vanishes almost surely.
2. Identify the vector laws by the [product formula for independence](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Independence/Basic.lean). Apply the same weighted average to both vectors.
3. Take preimages of the [closed tail](../../ELU/Probability/Gaussian/GramMatrices/Tails/GaussianGramTail.lean) and prove parameter measurability by sections of a measurable set. Threshold equality is included.

## Checks

The [example](../../examples/GaussianGramLaw.lean) reduces a perfectly correlated pair to weighted squares and checks the zero-scale atom. Run `python3 scripts/check.py dev examples/GaussianGramLaw.lean`. Native proof. Development API. Independent review pending.
