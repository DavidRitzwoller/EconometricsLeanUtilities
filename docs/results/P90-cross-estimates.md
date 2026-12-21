# P90 · Cross changes in paired Gaussian arrays

[Gaussian comparison and perturbations](topics/comparison.md) · [`pairedEventCov_interaction`](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/CrossChange.lean)

## Statement

For fixed margins $A,B$ and a cross matrix $R$, write $\Psi(R)$ for the covariance of two event indicators on the respective margins of a centered Gaussian array with independent columns. Suppose that the second event is even and both probabilities are at most $p$. The [domain](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/CrossEstimates.lean) requires that the full matrix have lower bound $cI$, $c>0$, and remain positive semidefinite when $R$ is multiplied by $t>1$.

If $R,T$ satisfy these conditions, $\max(\|R\|,\|T\|)\le b$ and $\|R-T\|\le e$ in Euclidean operator norm, then
$$
|\Psi(R)-\Psi(T)|\le 2C b e p,\qquad C=[(1-t^{-1})c^2]^{-1}.
$$
If the same conditions hold for each matrix $R_a$ retaining only entry $a$, then
$$
\left|\Psi(R)-\sum_a\Psi(R_a)\right|
 \le C p\sum_a |R_a|_{\rm entry}\sum_{b\ne a}|R_b|_{\rm entry}.
$$
Here the absolute value of a retained entry is the norm of its matrix.

## Proof

1. [Choose one whitening per margin](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/PairedCovariance.lean) via [P84](P84-gaussian-row-events.md). [Lower spectral bounds](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/SpectralLower.lean) give the domain by a small entrywise perturbation. At identity margins [an operator norm bound](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/PairedLower.lean) suffices.
2. [Standardize both margins](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/PairedStandardization.lean) in each column. Positivity at the enlarged cross block bounds the original standardized norm by $1/t$. The [events in standardized coordinates](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/PairedEvents.lean) stay fixed across cross blocks.
3. [Use the tensor estimates](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/CrossChange.lean) of [P89](P89-tensor-difference.md). Apply the [entrywise decomposition](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/CrossEntries.lean) with Mathlib's [matrix units](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Matrix/Basis.lean#L182). The difference from any single entry is bounded by the sum of all remaining absolute entries.

## Checks

See the [example](../../examples/CrossEstimates.lean). Run `python3 scripts/check.py dev examples/CrossEstimates.lean`. Native proof. Development API. Independent review pending.
