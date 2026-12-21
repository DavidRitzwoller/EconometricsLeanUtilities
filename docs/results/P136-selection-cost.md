# P136 · Cost of a change of selection matrix

## Statement

[SelectionMatrix.expected_cost](../../ELU/Probability/SelectionCost.lean) bounds the mean quadratic cost of the difference of symmetric binary matrices by four times a common bound on the two trace variances, a squared bound on the difference in expected traces and twice the squared operator bound times the expected number of disagreements. Entry events need not be independent.

## Proof blueprint

- The [trace identities](../../ELU/Probability/SelectionMatrix.lean) follow by expanding the finite sum using [variance of a sum](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Variance.lean#L313-L317) and indicator covariance. Sum over the four possible edges for sparse dependence.
- [QuadraticSpectralBounds](../../ELU/Probability/QuadraticSpectralBounds.lean) controls the trace of the square by the Frobenius norm. Its lower bound factors a positive covariance through a symmetric square root, then applies the inverse bound twice.
- For binary entries the squared change is the indicator of the symmetric difference. [SelectionVariance](../../ELU/Probability/SelectionVariance.lean) integrates the spectral upper bound. Use the mean-square change identity for the two traces to finish.
- [SparseExceptions](../../ELU/Algebra/SparseExceptions.lean) applies a uniform upper bound on a sparse support and a sharper bound on its complement. It also works for signed functions.

This is an internal derivation. The example applies the bound to isotropic quadratic variance under a sparse set of uncontrolled entries.

## Checks

See the [example](../../examples/SelectionCost.lean). Run `python3 scripts/check.py dev examples/SelectionCost.lean`. Native proof. Development API. Independent review pending.
