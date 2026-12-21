# P131 · Independent finite selection of quadratic forms

[Estimation and selection](topics/selection.md) · [`MatrixChoice.quadratic_mean`](../../ELU/Statistics/Selection/MatrixChoice.lean)

## Statement

A measurable symmetric random matrix with finite range, chosen independently of a centered Gaussian vector, gives a quadratic form with expectation equal to the expected covariance-weighted trace. The family includes second moments, squared changes, block calculations and a finite-range construction for binary entries.

## Proof blueprint

[FiniteChoice](../../ELU/Probability/Conditional/FiniteChoice.lean) partitions an integral by the values of the independent matrix. [MatrixChoice](../../ELU/Statistics/Selection/MatrixChoice.lean) applies the fixed-matrix Gaussian formulas on those events. [IndicatorMatrix](../../ELU/Statistics/Selection/IndicatorMatrix.lean) encodes a binary matrix by a Boolean array. [QuadraticChange](../../ELU/Statistics/Selection/QuadraticChange.lean) applies the same formulas to differences. [RandomQuadraticBlock](../../ELU/Statistics/Selection/RandomQuadraticBlock.lean) uses one independently chosen matrix for a block of correlated Gaussian vectors.

## Example and review

The [example](../../examples/MatrixChoice.lean) computes the mean sum of squares selected by an independent diagonal mask. Run `python3 scripts/check.py dev examples/MatrixChoice.lean`.

Native proof. Development API. Independent review pending.
