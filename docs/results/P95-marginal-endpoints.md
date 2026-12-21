# P95 · Gaussian marginal estimates in covariance units

[Gaussian comparison and perturbations](topics/comparison.md) · [`single_margin_change`](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/SingleMarginChange.lean)

## Statement

Consider two even events in blocks of $n$ rows and $d$ independent columns. Keep the cross covariance fixed with operator norm at most $r$. Suppose the full initial covariance is bounded below by $cI$, and change each margin by a symmetric matrix with entries of absolute value at most $b$. For $0<a<c$ and $nb/a\le3/4$, the [finite change and remainder bounds](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/MarginalEndpoints.lean) of [P93](P93-marginal-variation.md) apply with lower bound $c-a$ and perturbation size $b/a$.

With two rows in each block, row-sign invariant events and a single cross entry $x$, take a common reference with identity margins and $c\le1-|x|$. When both endpoints are within $b$ of this reference entrywise, [subtract the two expansions](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/SingleMarginChange.lean). The linear term depends only on the four variance changes. The error is bounded by twice the common remainder bound with $r=|x|$, assuming all endpoint and reference probabilities are bounded by $p\ge e^{-L}$ and $L\ge1$.

## Proof

1. [Subtract a scalar matrix](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/CovarianceSplit.lean) from both margins, retaining the lower bound $c-a$. Add it back through independent components whose covariance changes are divided by $a$. Use [P93](P93-marginal-variation.md).
2. Apply [P94](P94-score-reflection.md) to identify the [diagonal coefficients](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/SingleCrossScore.lean). The matrix units are Mathlib's [single-entry matrices](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Matrix/Basis.lean#L44). The coefficient bound uses $L=p=1$ and includes $x^2$.
3. The linear terms subtract exactly. The triangle inequality bounds the sum of the absolute errors.

## Checks

See the [example](../../examples/SingleMarginChange.lean). Run `python3 scripts/check.py dev examples/SingleMarginChange.lean`. Native proof. Development API. Independent review pending.
