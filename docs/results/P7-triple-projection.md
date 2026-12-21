# Directed order-three projections

[Martingales and dependent sums](topics/dependent-sums.md) · [`triple_projection_second`](../../ELU/Probability/TripleProjection.lean)

[TripleProjection](../../ELU/Probability/TripleProjection.lean) sums over ordered triples of distinct indices. For n ≥ 2, each directed pair in the last two positions occurs exactly n − 2 times. This count includes the empty sum at n = 2.

For each site specify a subfield of the ambient probability space that omits that site. The triple and pair must be measurable in every field omitting a site outside their indices. Conditional on the field omitting the first site, the conditional expectation of the triple must equal the pair. In each of the other two fields at the sites of the triple, their conditional expectations must agree. Equalities hold almost surely.

If every triple has second moment at most M, triple_projection_second bounds the second moment of the sum of the differences by 6n³M. To see this, subtract the projection. Orthogonality bounds each resulting second moment by M. For different index sets, conditioning on the field omitting a site unique to one triple eliminates the product. At most six permutations remain, each contributing at most M. The same counting argument applies directly to centered arrays in triple_sum_second.

This is a finite bound for a specified pair projection. Checking the conditional expectations for a particular sample law remains an application requirement. The result allows heterogeneous summands and supplies no general higher-order decomposition or normal approximation. Native proof pending independent review. [Examples](../../examples/TripleProjection.lean) check multiplicity and the boundary case.
