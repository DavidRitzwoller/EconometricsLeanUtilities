# P100 · Permutation averages in the word basis

[Gaussian chaos and covariance contractions](topics/chaos.md) · [`permutationCoeff_bound`](../../ELU/Algebra/Permutations/PermutationCoefficient.lean)

## Statement

For embeddings of a finite row by color array into an alphabet, the
linear functional [permutationCoeff](../../ELU/Algebra/Permutations/PermutationCoefficient.lean)
on words of length 2j evaluates a normalized pure power at the jth
moment of a uniform row permutation sum divided by j!. The functional
has norm at most (√(8m))^j for m colors and any number of rows.

## Proof blueprint

1. An average of permutation matrices has squared Frobenius norm at
   most the number of codes distinguishing orbits. Sum the return
   probabilities over words with the same code in
   [OrbitWeights](../../ELU/Algebra/Permutations/OrbitWeights.lean).
2. Sort the rows and mark the end of each run. The marks determine the
   equality relation on sorted rows. [RunEnds](../../ELU/Algebra/Permutations/RunEnds.lean)
   extends the resulting bijection to a permutation of all rows.
   Retain the color sequence, giving at most (2m)^j codes in
   [ColoredWords](../../ELU/Algebra/Permutations/ColoredWords.lean).
3. [PermutationPower](../../ELU/Algebra/Permutations/PermutationPower.lean) expands
   the power, averaging over letter positions as well as row labels.
   [PairedWords](../../ELU/Algebra/Permutations/PairedWords.lean) embeds pairs by
   concatenation. Apply Cauchy–Schwarz and √((2j)!)/j! ≤ 2^j.

## Sources

Native finite argument. Pinned Mathlib supplies
[permutation extension](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Logic/Equiv/Fintype.lean#L163),
[tuple sorting](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Fin/Tuple/Sort.lean#L99),
[the binomial bound](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Nat/Choose/Bounds.lean#L98)
and [Cauchy–Schwarz](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean#L167).

## Checks

See the [example](../../examples/PermutationCoefficient.lean). Run `python3 scripts/check.py dev examples/PermutationCoefficient.lean`. Native proof. Development API. Independent review pending.
