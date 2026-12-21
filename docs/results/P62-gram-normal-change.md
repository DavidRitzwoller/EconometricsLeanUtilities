# P62 · Normal comparison for perturbed Gram entries

[Gaussian comparison and perturbations](topics/comparison.md) · [`GaussianArray.gramTail_change`](../../ELU/Probability/Gaussian/GramMatrices/Comparison/GramNormalChange.lean)

## Statement and proof

Consider two centered Gaussian arrays with independent columns, the same nonzero weights, and positive semidefinite row covariance matrices. For a fixed ordered pair assume the marginal variances of both arrays lie in $[1/2,2]$ and the three covariance entries change by at most $R$. Let $K$ bound the maximum absolute weight divided by the Euclidean length of the weight vector. For any threshold, the two closed absolute tails of the weighted products differ by at most $256CK+36\sqrt d R$, where $C$ satisfies the [L4 Berry–Esseen inequality](L4-berry-esseen.md).

1. [GramVarianceChange](../../ELU/Probability/Gaussian/GramMatrices/Comparison/GramVarianceChange.lean) bounds the mean change in standard deviation units by $2\sqrt d R$ using the [finite sum inequality](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/Order/Chebyshev.lean#L143). The variance factor $ab+c^2$ is at least $1/4$ and changes by at most $8R$. The derivative of the log standard deviation with respect to this factor is at most two.
2. [GramNormalChange](../../ELU/Probability/Gaussian/GramMatrices/Comparison/GramNormalChange.lean) compares the two normal tails. Apply [GaussianGramApproximation](../../ELU/Probability/Gaussian/GramMatrices/Comparison/GaussianGramApproximation.lean) at both endpoints and use [P53](P53-gaussian-gram-law.md) to express the result as an inequality for the exact tails.

The example compares the normal approximations for two weighted sums of squares. The joint Gaussian laws can be singular.

## Checks

See the [example](../../examples/GramNormalChange.lean). Run `python3 scripts/check.py dev examples/GramNormalChange.lean`. Native proof. Development API. Independent review pending.
