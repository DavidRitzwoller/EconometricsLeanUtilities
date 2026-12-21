# P101 · Uniform matching coefficients

## Statement

Generate a perfect matching by a uniformly chosen bijection from two
copies of the edge labels to the vertices. The mean adjacency acts by
−1/(n−1) on centered vectors. With m copies, the average edge product
sum is −1/(2(n−1)) times the total squared norm of these vectors.
On normalized tensor powers, the mean quadratic has a representative
of norm at most √(mn)/(n−1). The jth moment divided by j! has a
representative of norm at most (√(8m))^j on arbitrary inputs.

## Proof blueprint and sources

The argument is native. [Matching](../../ELU/Algebra/Matching.lean)
constructs the fixed-point-free involution and proves the quadratic
bound. [UniformMatching](../../ELU/Algebra/UniformMatching.lean)
exchanges two labels. Summing the identical off-diagonal probabilities
over a row identifies each one. Use centering and divide by two since
each edge occurs twice. [MatchingTrace](../../ELU/Analysis/MatchingTrace.lean)
uses the diagonal two-letter words and Cauchy–Schwarz.
[MatchCoefficient](../../ELU/Analysis/MatchCoefficient.lean) shuffles
the right endpoints, preserving the uniform law, then applies
[P100](P100-permutation-coefficient.md).

The finite expectations use pinned Mathlib
[reindexing](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/BigOperators/Expect.lean#L434),
[sum interchange](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/BigOperators/Expect.lean#L143)
and [the absolute value bound](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/Order/BigOperators/Expect.lean#L176).

## Checks

See the [example](../../examples/Matching.lean). Run `python3 scripts/check.py dev examples/Matching.lean`. Native proof. Development API. Independent review pending.
