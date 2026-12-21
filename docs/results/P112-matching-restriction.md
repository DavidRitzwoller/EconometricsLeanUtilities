# P112 · Restricted matching observations

## Statement and proof blueprint

Observe an embedded n-row subarray of a Gaussian experiment on N
vertices with a weighted sum of matchings and arbitrary column means.
Row selection preserves the spectral and sparsity bounds. When
N ≤ n+1, the covariance total equals n + (2n−N)θ∑ⱼ wⱼ.
The prior comparison from [P111](P111-matching-distance.md)
continues to hold with the ambient dimension N in its bound.

[PrincipalDeletion](../../ELU/Algebra/PrincipalDeletion.lean) partitions
the full matrix using the observed set and its complement. The
omitted block is either empty or one diagonal entry.
[MatchingPrincipal](../../ELU/Probability/MatchingPrincipal.lean)
applies this identity to the matching row sums and bounds the restricted
row norms. [ShiftedRestriction](../../ELU/Probability/ShiftedRestriction.lean)
identifies the law on selected rows.
[RestrictedExperiment](../../ELU/Probability/RestrictedExperiment.lean)
uses the measurable preimage of each event.

## Sources

Native proof using the [Gaussian row map](../../ELU/Probability/GaussianPrincipalLaw.lean#L25)
and pinned Mathlib on
[complementary sums](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L188)
and [sets of size at most one](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Finset/Card.lean#L739).

## Checks

See the [example](../../examples/RestrictedExperiment.lean). Run `python3 scripts/check.py dev examples/RestrictedExperiment.lean`. Native proof. Development API. Independent review pending.
