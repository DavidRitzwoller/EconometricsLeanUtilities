# P136 · Variance and changes of binary matrices

[Estimation and selection](topics/selection.md) · [`SelectionMatrix.expected_change`](../../ELU/Statistics/Selection/SelectionVariance.lean)

## Statement

For two binary selection matrices, the mean quadratic variance of their difference is bounded by twice the squared operator bound times the sum of entrywise disagreement probabilities. The statement allows dependence between decisions. Related estimates treat traces, lower spectral bounds and sparse exceptions.

## Proof blueprint

[SelectionMatrix](../../ELU/Statistics/Selection/SelectionMatrix.lean) expands the covariance-weighted trace and its variance. [QuadraticSpectralBounds](../../ELU/Algebra/Matrices/QuadraticSpectralBounds.lean) controls the quadratic variance by a Frobenius norm. [SelectionVariance](../../ELU/Statistics/Selection/SelectionVariance.lean) uses the identity between a squared binary change and the indicator of a symmetric difference. [SparseExceptions](../../ELU/Statistics/Selection/SparseExceptions.lean) sums the bounds on and off an exceptional support.

## Mathlib inputs

[variance of a sum](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Variance.lean#L313-L317)

## Example and review

The [example](../../examples/SelectionCost.lean) applies the bound with identity covariance and a sparse graph of uncontrolled entries. Run `python3 scripts/check.py dev examples/SelectionCost.lean`.

Native proof. Development API. Independent review pending.
