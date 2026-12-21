# P14 · Variance of first-order weighted quadratic forms

[Martingales and dependent sums](topics/dependent-sums.md) · [`FiniteOrder.first_order_variance`](../../ELU/Probability/FirstOrderVariance.lean)

Import `ELU.Probability.FirstOrderVariance`. The public theorem is [first_order_variance](../../ELU/Probability/FirstOrderVariance.lean). The [example](../../examples/FirstOrderVariance.lean) takes the row equal to its own score. The resulting form pairs squared scores.

## Statement

Let $W_i$ be independent random variables indexed by a finite set. Each score $V_i$ is a centered function of $W_i$ with $|V_i|\le B$ almost surely. Write
$$
f_i=c_i+\sum_r U_{ir}(W_r),\qquad
\mathbb E U_{ir}=0,\qquad |U_{ir}|\le D\ \text{almost surely},\qquad
\operatorname{Var}(f_i)\le T.
$$
The same coordinate may enter many rows, including its own. The laws may differ. The Lean inputs give the components explicitly and bound the second moment of their sum, which equals the row variance by centering.

Let $K$ be symmetric with zero diagonal, $|K_{ij}|\le 1$ and $\sum_j|K_{ij}|\le m$ for $m\ge1$. Then
$$
\operatorname{Var}\left(\sum_{i,j} K_{ij}V_i f_i V_j f_j\right)
\le 17408 B^4\left[m\sum_i c_i^4+
(mT+m^2D^2)\sum_i\mathbb E f_i^2\right].
$$

## Proof

1. [Remove one coordinate](../../ELU/Probability/FirstOrder/LocalVariance.lean) using [P13](P13-finite-order-bilinear.md). The active part costs at most four times its energy by orthogonality. [Apply the estimate twice](../../ELU/Probability/FirstOrder/ArrayVariance.lean), grouping by rows and then columns. This bounds the variance by entry second moments and the costs of the two single projections, provided the double projections are constant.
2. Expand each [additive row](../../ELU/Probability/FirstOrder/Additive.lean). Each [product](../../ELU/Probability/FirstOrder/Products.lean) uses at most four coordinates per summand. After one [projection](../../ELU/Probability/FirstOrder/Projection.lean), the other score multiplies a linear combination of two omitted rows and a constant. Integrating out the other score coordinate leaves a constant.
3. Bound the [fourth moment](../../ELU/Probability/FirstOrder/Fourth.lean) by applying the one-coordinate estimate to the square of the centered sum. Bound each [projected entry](../../ELU/Probability/FirstOrder/PairBounds.lean) using the coordinate cap. [Weighted Cauchy–Schwarz](../../ELU/Probability/FirstOrder/Weighted.lean) costs a second row sum for the projected terms.

## Scope and review

The numerical constant is conservative. The result allows empty index sets, zero rows and degenerate scores. A row bound below one can be enlarged to one. Application conditional on other information requires verifying the independent law and row representation on the conditional sections. The proof uses elementary projections and the native P13 decomposition. Agent review completed. Independent human review pending. Experimental API.
