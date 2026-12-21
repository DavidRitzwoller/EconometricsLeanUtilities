# P84 · Contraction of even Gaussian row events

[Gaussian chaos and covariance contractions](topics/chaos.md) · [`GaussianArray.even_rows`](../../ELU/Probability/Gaussian/Comparison/GaussianRowEvents.lean)

## Statement and proof

[**GaussianEventVector**](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/GaussianEventVector.lean) writes an indicator covariance as the inner product of two centered indicators under the joint law. Each norm is at most the square root of the event probability. Apply [L10](L10-veraar.md) when the first event is even.

[**BlockWhitening**](../../ELU/Probability/Gaussian/Comparison/BlockWhitening.lean) whitens two principal groups separately. A common positive quadratic lower bound $c$ guarantees an inverse factor of norm at most $1/\sqrt c$ on each group. Thus a cross matrix $R$ gives squared cross correlation at most $\|R\|_{\mathrm F}^2/c^2$. This calculation uses [P74](P74-gaussian-array-comparison.md) and [P82](P82-tensor-transfer.md). The row sets can overlap.

[**RepeatedOperator**](../../ELU/Algebra/TensorProducts/RepeatedOperator.lean) preserves the upper bound on the Euclidean operator norm when the same matrix acts on each column. [**GaussianRowCoupling**](../../ELU/Probability/Gaussian/Comparison/GaussianRowCoupling.lean) identifies the joint covariance of both images via [block matrices](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Matrix/ColumnRowPartitioned.lean). [**GaussianRowEvents**](../../ELU/Probability/Gaussian/Comparison/GaussianRowEvents.lean) maps the events back to their original coordinates. No dimension factor enters the bound.

[**GramCovarianceContraction**](../../ELU/Probability/Gaussian/Comparison/GramCovarianceContraction.lean) specializes to weighted averages of products. For the first pair $(i,i)$ and second pair $(k,l)$ the bound is $(A_{ik}^2+A_{il}^2)\sqrt{p_{kl}}/c^2$. When $k=l$ the principal group contains one row, and the sum over distinct rows is bounded by the displayed two terms. The example derives zero covariance at an identity covariance for $i$ outside the second pair.

## Checks

See the [example](../../examples/GramCovarianceContraction.lean). Run `python3 scripts/check.py dev examples/GramCovarianceContraction.lean`. Native proof. Development API. Independent review pending.
