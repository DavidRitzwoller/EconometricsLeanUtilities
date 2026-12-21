# P108 · Sums of symmetric covariance perturbations

[Finite sums, matrices and inequalities](topics/support.md) · [`layerCov_lower`](../../ELU/Algebra/Matrices/LayerCovariance.lean)

## Statement

Let $A_e$ be symmetric matrices with $|z^\top A_e z|\le\|z\|^2$ for all $z$. For $\theta\ge0$ and $0\le w_j\le1$, the matrix $I+\theta\sum_j w_j A_{v_j}$ has lower spectral bound $1-m\theta$, where $m$ is the number of terms. The labels may repeat.

## Proof blueprint

[LayerCovariance](../../ELU/Algebra/Matrices/LayerCovariance.lean) expands the quadratic form. Apply the triangle inequality to the sum and bound each summand by the common quadratic envelope. Subtracting a multiple of the identity up to the lower bound leaves a positive semidefinite matrix. The update identity changes one weight at a time.

## Mathlib inputs

[matrix-vector multiplication of a sum](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Matrix/Basic.lean#L1217) · [dot products of sums](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Matrix/Mul.lean#L168) · [conjugate transpose of sums](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/LinearAlgebra/Matrix/ConjTranspose.lean#L395)

## Example and review

The [example](../../examples/LayerCovariance.lean) uses two possibly identical perturbations and subtracts three quarters of the identity. Run `python3 scripts/check.py dev examples/LayerCovariance.lean`.

Native proof. Development API. Independent review pending.
