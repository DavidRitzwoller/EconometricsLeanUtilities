# P147 · Joint Fourier remainder for two Gram entries

## Statement

[gramPair_taylor](../../ELU/Probability/GramPairTaylor.lean) compares joint transforms of two weighted sums of row products divided by the square root of d. The endpoints are within entrywise distance r of a reference with unit diagonal and the specified zero cross entries. The first coordinates can coincide. For r at most 1/16, d at least 128, weights in a positive compact interval and distance e between the endpoints, the remainder is bounded by a constant depending only on the weight interval times d r e divided by (1 + u²)(1 + v²).

## Proof blueprint

Expand the [four-coordinate matrix](../../ELU/Algebra/GramPairMatrix.lean) and bound the [trace](../../ELU/Algebra/GramPairTrace.lean) below using only the indicated entries. The [normalized symbol](../../ELU/Probability/GramPairSymbol.lean) then satisfies the [decay hypothesis](P146-array-transform-taylor.md). Compute the [dimension-four derivative scale](../../ELU/Probability/GramPairScale.lean), using the [cardinality of the permutation group](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Fintype/Perm.lean#L159). The two derivatives contribute d after normalization. The [frequency envelope](../../ELU/Probability/GramPairEnvelope.lean) retains a product of two [integrable functions](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean#L282).

Internal derivation. The example duplicates a coordinate of an identity covariance and applies the transform bound at the resulting singular matrix.

## Checks

See the [example](../../examples/GramPairTaylor.lean). Run `python3 scripts/check.py dev examples/GramPairTaylor.lean`. Native proof. Development API. Independent review pending.
