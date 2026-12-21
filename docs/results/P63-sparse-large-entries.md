# P63 · Sparse rows with separate large-entry bounds

[Finite sums, matrices and inequalities](topics/support.md) · [`sparse_large_sum`](../../ELU/Algebra/FiniteSums/SparseLargeEntries.lean)

## Statement and proof

Suppose a matrix $a$ has at most $s$ nonzero off-diagonal entries per row and absolute row sums at most $D$. Let $f$ vanish on its zeros. If $|f_{ij}|\le B$ for $|a_{ij}|\le\rho$ and $|f_{ij}|\le C$ otherwise, with $\rho>0$, the absolute sum in each row is at most $(s+1)B+(D/\rho)C$.

1. [SparseLargeEntries](../../ELU/Algebra/FiniteSums/SparseLargeEntries.lean) splits a row at the cutoff, applies [P35](P35-row-aggregation.md) to small entries and charges each large entry at least $\rho$ against the row sum.
2. For errors given by weighted expectations, [WeightedAffineBound](../../ELU/Algebra/FiniteSums/WeightedAffineBound.lean) turns $|X|\le a+bR$ into $E[|W||X|]\le aE|W|+bE[|W|R]$ using the moment conditions and integral monotonicity.

The examples apply the cutoff to a row of squared coefficients and the expectation bound to a random response.

## Checks

See the [example](../../examples/SparseLargeEntries.lean). Run `python3 scripts/check.py dev examples/SparseLargeEntries.lean`. Native proof. Development API. Independent review pending.
