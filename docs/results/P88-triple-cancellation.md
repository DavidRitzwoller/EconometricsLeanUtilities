# P88 · Centered sums over sparse triples

[Finite sums, matrices and inequalities](topics/support.md) · [`sparse_triple_cancellation`](../../ELU/Algebra/FiniteSums/TripleCancellation.lean)

## Statement and proof

[TripleCancellation](../../ELU/Algebra/FiniteSums/TripleCancellation.lean) considers a matrix on $n$ indices with nonzero diagonal and at most $s$ other supported entries per row. Suppose $|f|\le P$, $|g|\le Q$ and $g$ sums to zero on all ordered triples. On triples with all three connecting entries zero assume $|f-g|\le R$. The sum of $f$ on distinct ordered triples has absolute value at most
$$
3 n^2(s+1)(P+Q)+n^3 R.
$$
Subtract the full sum of $g$. Every repeated triple now lies in the union of the three supports. The [row counts](P68-pair-contractions.md) bound the cost of that union. Summing the remainder over all triples supplies the last term.

When $\sum_i x_i=0$, the correction $x_i^2 x_j x_k(a_i+b_j+c_k)$ sums to zero. Distribute over the three terms and [factor the finite sums](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/BigOperators/Ring/Finset.lean). Each term contains at least one unrestricted centered sum. The example removes the diagonals with a bounded weight on the repeated position.

## Checks

See the [example](../../examples/TripleCancellation.lean). Run `python3 scripts/check.py dev examples/TripleCancellation.lean`. Native proof. Development API. Independent review pending.
