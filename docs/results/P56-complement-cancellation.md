# P56 · Centered pair sums on sparse complements

[Finite sums, matrices and inequalities](topics/support.md) · [`abs_zero_entries_of_cancellation`](../../ELU/Algebra/FiniteSums/ComplementCancellation.lean)

## Statement and proof

[ComplementCancellation](../../ELU/Algebra/FiniteSums/ComplementCancellation.lean) treats a reference matrix of size $n$ with at most $s$ nonzero entries off the diagonal per row. Let $g$ sum to zero with entries bounded by $B$ in absolute value. If $|f-g|≤C$ on the zero entries of the matrix, then the sum of $f$ over those entries has absolute value at most $n(s+1)B+n^2 C$.

1. A centered vector $x$ gives a zero complete sum for $x_i x_j (v_i+v_j)/2$ by factoring each of the two sums.
2. Replace the sum of the linear term over the zeros by its negative over the nonzero entries.
3. Use the [row bounds](P35-row-aggregation.md) for both parts. Only the linear term needs sparsity.

## Checks

The [example](../../examples/ComplementCancellation.lean) chooses the effects to be the squared uncentered observations. Run `python3 scripts/check.py dev examples/ComplementCancellation.lean`. Native proof. Development API. Independent review pending.
