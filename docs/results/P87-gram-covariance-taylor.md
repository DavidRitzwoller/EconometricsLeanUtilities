# P87 · Taylor expansion of Gaussian Gram covariances

[Gaussian comparison and perturbations](topics/comparison.md) · [`weightedGramCov_linear_change`](../../ELU/Probability/Gaussian/GramMatrices/Comparison/GramCovarianceTaylor.lean)

## Statement

Let $E,F$ be measurable events of an array with $m$ rows and $d$ independent centered Gaussian columns. Suppose that changing the signs of entire rows preserves both events. At row covariance $I$, the [directional derivative](../../ELU/Probability/Gaussian/Perturbation/Derivatives/ArrayTaylor.lean) of the indicator covariance in any symmetric direction $H$ is $\sum_i H_{ii}a_i$. The coefficients have absolute value at most $24(\sqrt{md}+1)$.

If every eigenvalue of $H$ has absolute value at most $r\le3/4$ and the probability of $E$ is at most $q$ along $I+tH$ for $0\le t\le1$, the error after the linear term is at most
$$
374(4r)^2(\sqrt{mdL}+L)^2q,\qquad L\ge1,\quad e^{-L}\le q.
$$
The [Gram event specialization](../../ELU/Probability/Gaussian/GramMatrices/Comparison/GramCovarianceTaylor.lean) compares two endpoints with entries within $\epsilon$ of identity by taking $r=m\epsilon$. Only the first pair needs distinct indices. The weights, weak absolute threshold and ordering of the rows are fixed. The submatrix identity permits a common relabeling, including repeated rows, by restricting a single Gaussian sample.

## Proof

1. [Diagonalize the perturbation once](../../ELU/Algebra/Matrices/ArraySpectralPath.lean). Every transformed variance is affine with relative speed at most $4r$. Apply [P86](P86-diagonal-covariance.md) on the preimages of the fixed events.
2. [Rotate the score back](../../ELU/Probability/Gaussian/Perturbation/Derivatives/ArrayScore.lean) by quadratic congruence and [cyclicity of trace](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/LinearAlgebra/Matrix/Trace.lean#L174). Use [change of variables on a set](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Bochner/Set.lean#L555). [Flip one row](../../ELU/Probability/Gaussian/Perturbation/Derivatives/RowSign.lean) to eliminate each cross term. The argument also applies to the intersection.
3. [Collect the diagonal coefficients](../../ELU/Probability/Gaussian/Perturbation/Derivatives/ArrayLinear.lean) using the product rule. Apply the first moment bound to a single diagonal direction and take $L=q=1$. Use [P74](P74-gaussian-array-comparison.md) for the Frobenius estimate and [P76](P76-gaussian-blocks-comparison.md) for the marginal reduction. Subtract the two expansions about identity.

The example verifies a zero derivative and a finite quadratic error for a pure correlation change.

## Checks

See the [example](../../examples/GramCovarianceTaylor.lean). Run `python3 scripts/check.py dev examples/GramCovarianceTaylor.lean`. Native proof. Development API. Independent review pending.
