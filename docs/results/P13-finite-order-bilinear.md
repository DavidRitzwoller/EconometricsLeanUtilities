# P13 · Finite-order bilinear inequality

[Martingales and dependent sums](topics/dependent-sums.md) · [`FiniteOrder.finite_order_bilinear`](../../ELU/Probability/FiniteOrderBilinear.lean)

Import `ELU.Probability.FiniteOrderBilinear`. The public theorem is [`ELU.FiniteOrder.finite_order_bilinear`](../../ELU/Probability/FiniteOrderBilinear.lean). The [example](../../examples/FiniteOrderBilinear.lean) uses a fourth-order product with absolute sum twelve and also checks zero weights.

## Statement

Let $(W_i)_{i\in I}$ be independent measurable random variables on a probability space, with $I$ finite. Their laws can differ. Let $K$ be a deterministic real matrix, symmetric off the diagonal, with $|K_{ij}|\leq 1$ for $i\ne j$ and $\sum_{j\ne i}|K_{ij}|\leq m$ for every $i$, where $m\geq 0$. The diagonal is arbitrary.

Each $f_i$ and $g_i$ must agree almost surely with a finite sum of square-integrable functions, each measurable with respect to at most four coordinates. The sets of coordinates can overlap. The [`LocalSum`](../../ELU/Probability/FiniteOrder/CoordinateExpansion.lean) hypothesis allows a different number of terms for each function. There is no bound on this number. The inputs need no centering.

Write $W_{-i}$ for the vector omitting $i$. Define the [cost](../../ELU/Probability/FiniteOrder/LeaveOneOutExpansion.lean) by

$$
Q_m(f)=\sum_i \mathbb E[f_i^2]+
m\sum_i\mathbb E\!\left[\mathbb E[f_i\mid W_{-i}]^2\right].
$$

The theorem gives

$$
\mathbb E\left|\sum_i\sum_{j\ne i}K_{ij}f_i g_j\right|
\leq C\sqrt{Q_m(f)}\sqrt{Q_m(g)}.
$$

The constant `bilinearConstant` is universal. Its explicit value is conservative. Zero energies, empty index sets and $m=0$ require no separate convention. [`bilinear`](../../ELU/Probability/FiniteOrderBilinear.lean) gives the zero-diagonal matrix version, including integrability.

## Proof

1. [Project out one site](../../ELU/Probability/FiniteOrder/CoordinateProjection.lean) by integrating its independent law. [Split recursively](../../ELU/Probability/FiniteOrder/CoordinateExpansion.lean) into the projection and its residual. Previously centered sites remain centered. Each resulting component vanishes in conditional mean when any of its sites is omitted. [Orthogonality](../../ELU/Probability/FiniteOrder/CoordinateEnergy.lean) gives the sum of component energies.
2. Subtract the leave-one-out means. Each remaining component contains its distinguished site. In an ordered pair of components the union of supports therefore has at most six sites beyond the two endpoints.
3. Assign the endpoints to distinct groups and retain the other active sites in a common background. [Split each side](../../ELU/Probability/FiniteOrder/PartitionSlices.lean) according to whether it uses the opposite endpoint. [The fixed-partition estimate](../../ELU/Probability/FiniteOrder/FixedPartition.lean) bounds each of the four products by the product of the two energy square roots. Double slices for different opposite sites have disjoint sets of components. For the single slices, [truncate the weighted row sums](../../ELU/Probability/FiniteOrder/SeparateBilinear.lean) before taking conditional second moments and remove the truncation by dominated convergence. This avoids assuming fourth moments.
4. For background probability $t$, the probability of matching a pair with $d$ additional sites is $((1-t)/2)^2 t^d$. [Interpolation](../../ELU/Probability/FiniteOrder/PartitionInterpolation.lean) verifies the identity on every monomial of degree zero through six using the seven nodes $r/12$, $0\leq r\leq 6$. The [signed average](../../ELU/Probability/FiniteOrder/PartitionReconstruction.lean) recovers all four products simultaneously. Its total variation is at most $V=\sum_r |\lambda_r|/((1-r/12)/2)^2$, where $\lambda_r$ are the interpolation weights at one.
5. For each [mixed product](../../ELU/Probability/FiniteOrder/ActiveSum.lean), group the centered terms by support. At most four distinguished indices occur in one support. Cauchy–Schwarz and the row bound give a factor of two for each mixed product. The product of the two means contributes one. The resulting constant is $C=4V+5$.

## Scope and review

The proof is closed for the unconditional inequality on a finite index type. Applying it given auxiliary information requires a separate argument identifying the conditional laws, components and leave-one-out means. The bound assumes deterministic weights on the probability space where it is applied. The proof and statement have received an agent review. Independent human review remains pending. The API is experimental.
