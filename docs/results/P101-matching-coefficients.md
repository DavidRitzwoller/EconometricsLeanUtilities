# P101 · Uniform perfect matchings

[Resampling and finite populations](topics/resampling.md) · [`matchForm_center_mean`](../../ELU/Algebra/Permutations/UniformMatching.lean)

## Statement

Label the two endpoints of each edge by a uniform bijection to a finite vertex set. For $n>1$ vertices and a nonempty space of such bijections, the expected partner matrix acts on centered vectors by $-1/(n-1)$. The expected sum of edge products over copies equals minus the total squared norm divided by $2(n-1)$ when each copy is centered.

## Proof blueprint

[Matching](../../ELU/Algebra/Permutations/Matching.lean) constructs the involution, rules out fixed points and proves symmetry. In [UniformMatching](../../ELU/Algebra/Permutations/UniformMatching.lean), exchanging two candidate partners gives equal probabilities. Each row sums to one. Summing over the centered coordinates yields the formula. Hermitian symmetry follows entry by entry.

## Mathlib inputs

[reindexing](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/BigOperators/Expect.lean#L434) · [sum interchange](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/BigOperators/Expect.lean#L143)

## Example and review

The [example](../../examples/Matching.lean) computes the factor for four vertices and an arbitrary finite set of copies. Run `python3 scripts/check.py dev examples/Matching.lean`.

Native proof. Development API. Independent review pending.
