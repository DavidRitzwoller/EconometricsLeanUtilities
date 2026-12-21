# Weighted centered sums

[Martingales and dependent sums](topics/dependent-sums.md) · [`weighted_centered_sum_second`](../../ELU/Probability/WeightedProjection.lean)

[WeightedProjection](../../ELU/Probability/WeightedProjection.lean) extends the orthogonality argument in [P7](P7-triple-projection.md). Each term has a finite set of active indices. For each index specify a subfield that omits it. A term must be measurable if the omitted index is inactive and have conditional mean zero if it is active. Equalities hold almost surely.

Bound each second moment by a product of two nonnegative weights. Suppose the first weights for each distinct set of active indices sum to at most C. Then the second moment of the sum is at most C times the sum of all second weights. The proof conditions on an index in the symmetric difference to eliminate products from distinct sets. For identical sets it applies Cauchy–Schwarz and the arithmetic-geometric mean inequality before interchanging the two finite sums. Neither factor needs to be positive.

The [example](../../examples/WeightedProjection.lean) checks a repeated centered variable for which the factor from the repeated index set is necessary. Native proof pending independent review.
