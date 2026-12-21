# P76 · Gaussian blocks and fourth moments

[Gaussian vectors and arrays](topics/arrays.md) · [`GaussianArray.weightedGramCov_eq`](../../ELU/Probability/Gaussian/Comparison/GaussianBlockComparison.lean)

## Statement and proof

1. [PrincipalPerturbation](../../ELU/Probability/Gaussian/Comparison/PrincipalPerturbation.lean) passes the lower quadratic bound $c$ to an injectively indexed principal submatrix of dimension $m$. Apply positivity to the matrix minus $cI$. Entry errors bounded by $e\ge0$ change the quadratic form by at most $me\|x\|_2^2$ using [Cauchy–Schwarz](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/Order/Chebyshev.lean#L143). The Frobenius distance is at most $me$.
2. [GaussianPrincipalLaw](../../ELU/Probability/Gaussian/Arrays/GaussianPrincipalLaw.lean) constructs the law of $d$ centered Gaussian vectors of any common positive semidefinite covariance. It uses the symmetric square root and standard independent coordinates. Restricting rows amounts to restricting the covariance to those rows.
3. [GaussianBlockComparison](../../ELU/Probability/Gaussian/Comparison/GaussianBlockComparison.lean) applies [P74](P74-gaussian-array-comparison.md) when $me<c$. For measurable events the covariance change is at most $9\sqrt d\,me/(2c)$. The weighted Gram event includes equality at the threshold. Its joint law can be realized on any array with the specified covariance.
4. [GaussianFourthSum](../../ELU/Probability/Gaussian/Moments/GaussianFourthSum.lean) controls the weights for comparisons indexed by four coordinates. With $D$ an absolute row sum bound on the covariance, the sum of absolute fourth moments in the sense $\sum_{i,j,k,l}|E[X_iX_jX_kX_l]|$ is at most $3m^2D^2$. Apply [L5](L5-isserlis.md) and [P68](P68-pair-contractions.md). A bounded coefficient multiplies this estimate by its supremum bound.

The example compares two rows after adding $1/20$ to each unit variance and checks the fourth moment estimate for independent unit normals.

## Checks

See the [example](../../examples/GaussianBlocksComparison.lean). Run `python3 scripts/check.py dev examples/GaussianBlocksComparison.lean`. Native proof. Development API. Independent review pending.
