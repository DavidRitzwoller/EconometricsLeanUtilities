# L12 · Characteristic function of a Gaussian quadratic form

[Gaussian moments and quadratic forms](topics/gaussian-moments.md) · [`muirhead_quadraticTransform`](../../ELU/Literature/MuirheadQuadratic/Theorem.lean)

## Source and scope

Robb J. Muirhead (1982), [*Aspects of Multivariate Statistical Theory*](https://doi.org/10.1002/9780470316559), pp. 28–29, proof of Theorem 1.4.2, equation (1). The original argument diagonalizes the coefficient matrix for a Gaussian with identity covariance and allows nonzero mean. We use the transform in that proof with mean zero. We include an arbitrary positive semidefinite covariance by first factoring it. The chi-square characterization is outside this entry.

## Statement correspondence

[GaussianQuadraticTransform](../../ELU/Literature/MuirheadQuadratic/Statement.lean) takes a centered Gaussian vector with covariance M and a real symmetric coefficient matrix A in any finite dimension. Write φ for the expectation of exp(i XᵀAX). Then φ² det(I − 2iMA) = 1. The frequency is absorbed in A. The squared identity retains all the information used here and avoids a complex square-root convention. The integral itself specifies the branch. Negative eigenvalues and zero eigenvalues are allowed. Target `ELU.muirhead_quadraticTransform (Ω I) : ELU.GaussianQuadraticTransform Ω I` with the measurable space and finite index instances in the statement.

## Proof blueprint

Use [covariance diagonalization](../../ELU/Algebra/Matrices/QuadraticSpectrum.lean), including the singular case. Compute the [one-dimensional squared transform](../../ELU/Probability/Gaussian/CharacteristicFunctions/SquareCharacteristic.lean) by the [complex Gaussian integral](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean#L180). Multiply the independent factors and apply [the determinant identity](../../ELU/Probability/Gaussian/CharacteristicFunctions/QuadraticDeterminant.lean), using the [cyclic permutation identity](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/LinearAlgebra/Matrix/SchurComplement.lean#L412).

## Verification and review

The [proof](../../ELU/Literature/MuirheadQuadratic/Theorem.lean) has the full stated type. The [example](../../examples/MuirheadQuadratic.lean) checks it and constructs a singular two-coordinate input by duplicating a standard Gaussian coordinate. Focused compilation passed. Development API. Compiled audit and replay are tracked by commit. Independent mathematical review pending.
