# P85 · Sparse triple sums with repeated labels

## Statement and proof

[**SparseTriple**](../../ELU/Algebra/SparseTriple.lean) fixes the first index and separates the other two by a symmetric support relation. At most $s$ off-diagonal entries occur per row. The squared row weights have sum at most $D$. Supported edges incur $B(w_k^2+w_l^2+e)$. An unsupported edge costs at most $Q$ when at least one of its endpoints is supported in the first row, and at most $P$ otherwise. The sum for a fixed row is bounded by
$$
 B(2D+ne)(s+1)+2Qn(s+1)+n^2P.
$$
Use [P68](P68-pair-contractions.md) to sum the support indicators over either endpoint. The triangle inequality and pair interchange bound the quadruples with a diagonal pair by twice the sum for a fixed diagonal position, retaining the original denominator $n^4$. The proof uses [finite sums](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/BigOperators/Ring/Finset.lean). The example counts repeated labels under diagonal support.

## Checks

See the [example](../../examples/SparseTriple.lean). Run `python3 scripts/check.py dev examples/SparseTriple.lean`. Native proof. Development API. Independent review pending.
