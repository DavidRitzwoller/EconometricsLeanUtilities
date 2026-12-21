# P80 · Gram block marginals and equal pairs

## Statement and proof

[GramBlockMarginals](../../ELU/Probability/GramBlockMarginals.lean) records the symmetries from swapping the indices of either Gram entry and exchanging the two events. For a positive semidefinite covariance, the marginal event probability agrees with the two-coordinate formula at the geometric mean of the two variances and the corresponding correlation.

1. Use the canonical Gaussian sample from [P76](P76-gaussian-blocks-comparison.md) to identify the marginal law. The absolute covariance of two event indicators is bounded by the probability of the first.
2. For diagonal entries within $R$ of one and a cross entry of magnitude at most $R\le1/4$, the geometric mean differs from one by at most $R$. Apply the forward direction of [P60](P60-variance-transport.md) to the two variances in the rotated coordinates. The probability plus $\exp(-L)$ grows by at most $\exp(32R(\sqrt{dL}+L))$ relative to its value at the identity, for $L\ge1$.
3. [EqualPairBound](../../ELU/Algebra/EqualPairBound.lean) applies the order symmetry in [P79](P79-quad-partition.md). With $n$ labels and at most $s$ nonzero off-diagonal entries per row, use a bound $C$ on the support and $p$ on all remaining off-diagonal pairs. The absolute contribution is at most $2n(sC+np)/n^4$.

The example checks a reversed pair at identity covariance and a diagonal support matrix.

## Checks

See the [example](../../examples/GramBlockMarginals.lean). Run `python3 scripts/check.py dev examples/GramBlockMarginals.lean`. Native proof. Development API. Independent review pending.
