# P165 · Empirical distributions of sparsely dependent pairs

[Empirical distributions and quantiles](topics/empirical.md) · [`empiricalCDF_variance_bound`](../../ELU/Statistics/EmpiricalDistributions/SparseEmpiricalCDF.lean)

## Statement

For a square array of random scores on a finite nonempty set of size `n`, count all ordered pairs at a fixed weak cutoff. Suppose each row of a deterministic matrix has at most `s` nonzero off-diagonal entries. If the distribution functions at zero entries of the matrix differ from a given probability by at most `e`, the expected empirical distribution differs by at most `e + (s+1)/n`. If two scores are independent whenever the four cross entries vanish, the variance is at most `4(s+1)/n`. Measurable transforms of row inner products of centered Gaussian arrays with factored covariance satisfy the latter independence condition.

## Proof and sources

Expand both moments by [summing over products](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Fintype/BigOperators.lean#L274). Charge one unit of possible error to each exceptional mean. For the variance, the [pair covariance identity and Gaussian independence](P67-selected-gaussian-products.md) eliminate terms with four zero cross entries. The [support bound](P68-pair-contractions.md) counts the remaining terms, each of absolute value at most one. Neither independence of the whole array of scores nor a limit in the number of columns is required.

## Declarations

[Pair identities](../../ELU/Statistics/EmpiricalDistributions/PairEmpiricalCDF.lean), [sparse bounds](../../ELU/Statistics/EmpiricalDistributions/SparseEmpiricalCDF.lean) and [Gaussian specialization](../../ELU/Statistics/EmpiricalDistributions/GaussianEmpiricalCDF.lean).

## Checks

See the [example](../../examples/GaussianEmpiricalCDF.lean). Run `python3 scripts/check.py dev examples/GaussianEmpiricalCDF.lean`. Native proof. Development API. Independent review pending.
