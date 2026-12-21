# P68 · Sparse support and pair contractions

## Statement and proof

Let $a$ have at most $s$ off-diagonal nonzeros per row on an index set of size $n$. Let $w$ be symmetric with absolute row sums at most $D$. All four indices below are ordered. The weights $f_{ijkl}$ have absolute value at most one.

1. [CrossSupport](../../ELU/Algebra/CrossSupport.lean) assumes $f_{ijkl}=0$ if all four entries of $a$ across $(i,j)$ and $(k,l)$ vanish. The absolute sum of $w_{ij}w_{kl}f_{ijkl}$ is at most $4n(s+1)D^2$. Bound the indicator of a union by four indicators. For fixed $i,j$ sum in $k,l$, using symmetry to exchange the two ends. The [sparse row estimate](../../ELU/Algebra/RowAggregation.lean) gives the factor $s+1$. Sum the remaining absolute row weights.
2. [PairContractions](../../ELU/Algebra/PairContractions.lean) uses $h_{ijkl}=w_{ik}w_{jl}+w_{il}w_{jk}$. Its absolute sum over the final two indices is at most $2D^2$. The full sum of absolute values is at most $2n^2D^2$. If $|f_{ijkl}|\le p$ whenever $a_{ij}=a_{kl}=0$, the absolute value of the sum of $hf$ is at most $4n(s+1)D^2+2n^2D^2p$. Use one support bound for each pair and exchange the two pairs with the [finite product sum identity](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Fintype/BigOperators.lean#L276).

The examples apply the first result when only shared indices can contribute and the second row estimate to matrices with absolute row sums at most one.

## Checks

See the [example](../../examples/PairContractions.lean). Run `python3 scripts/check.py dev examples/PairContractions.lean`. Native proof. Development API. Independent review pending.
