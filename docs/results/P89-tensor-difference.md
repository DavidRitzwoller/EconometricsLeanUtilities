# P89 · Changes and interactions of Gaussian tensor transfers

[Gaussian chaos and covariance contractions](topics/chaos.md) · [`tensorTransfer_interaction`](../../ELU/Algebra/TensorProducts/TensorDifference.lean)

## Statement

Let $S,T$ have Euclidean operator norms at most both $r<1$ and $b$, with $\|S-T\|\le e$. On inputs with zero terms of orders zero and one, the [difference of transfers](../../ELU/Algebra/TensorProducts/TensorDifference.lean) has norm at most $2be/(1-r)$. If $S=\sum_k S_k$ with each $\|S_k\|\le r$, the difference between the transfer of the sum and the sum of the transfers has norm at most
$$
(1-r)^{-1}\sum_k\|S_k\|\|S-S_k\|.
$$
The bounds hold with any nonnegative upper estimates on the norms in the numerator.

## Proof

Extend [P82](P82-tensor-transfer.md) by [finite addition](../../ELU/Algebra/TensorProducts/MatrixBoundSum.lean) and [tensoring one factor](../../ELU/Algebra/TensorProducts/WordPrepend.lean). [Expose the first changed slot](../../ELU/Algebra/TensorProducts/WordDifference.lean) in degree $m$ and bound each term by $r^{m-1}e$. For $m\ge2$ retain a further factor $b$ to obtain $mr^{m-2}be$. The geometric bound is uniform even at $r=0$.

For the [interaction](../../ELU/Algebra/TensorProducts/WordInteraction.lean), expand the first factor of the full power as a sum. The term with first factor $S_k$ contains the difference of the remaining powers at $S$ and $S_k$. Apply the first estimate at degree $m-1$. This finite polynomial expansion requires strict bounds only on the given matrices. Sum the energy over the degrees using [Hilbert direct sums](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/InnerProductSpace/l2Space.lean).

[Gaussian event transfer](../../ELU/Probability/Gaussian/Comparison/GaussianEventTransfer.lean) uses [L9](L9-janson.md) and [P83](P83-gaussian-coefficients.md). Centering and evenness remove the two low orders. The product of the norms of two centered indicators is at most a common probability bound.

## Checks

See the [example](../../examples/TensorDifference.lean). Run `python3 scripts/check.py dev examples/TensorDifference.lean`. Native proof. Development API. Independent review pending.
