# P138 · Concentration of binary matrix counts

[Estimation and selection](topics/selection.md) · [`SelectionMatrix.count_tail`](../../ELU/Statistics/Selection/SelectionTails.lean)

## Statement

Suppose an $n\times n$ symmetric matrix of event indicators has inclusion probability $p\in(0,1]$ off an exceptional array with at most $s$ nonzero off-diagonal entries per row. Assume that event covariances vanish when all four cross entries are zero. For $0<\varepsilon\le1$ and $s+1\le n\varepsilon p/256$ the probability of fewer than $n^2p/2$ selected entries is at most $\varepsilon/2$. The row bound has additional joint inclusion hypotheses.

## Proof blueprint

[SelectionCount](../../ELU/Statistics/Selection/SelectionCount.lean) sums the covariance expansion over the exceptional neighbors of each pair. [SelectionRows](../../ELU/Statistics/Selection/SelectionRows.lean) expands sums of squared row totals. [SelectionTails](../../ELU/Statistics/Selection/SelectionTails.lean) applies Chebyshev's inequality to the total and Markov's inequality to the row statistic. [CenteredFrobenius](../../ELU/Algebra/Matrices/CenteredFrobenius.lean) gives the separate deterministic cost of double centering.

## Mathlib inputs

[Chebyshev](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Variance.lean#L422) · [Markov](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L1185)

## Example and review

The [example](../../examples/SelectionTails.lean) uses uncorrelated selections on disjoint pairs with unrestricted diagonal probabilities. Run `python3 scripts/check.py dev examples/SelectionTails.lean`.

Native proof. Development API. Independent review pending.
