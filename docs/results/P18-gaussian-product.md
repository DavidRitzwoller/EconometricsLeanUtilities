# P18 · Finite products of Gaussian laws

[Gaussian vectors and arrays](topics/arrays.md) · [`covariance_standardGaussian_pi`](../../ELU/Probability/Gaussian/Arrays/GaussianProduct.lean)

[GaussianProduct](../../ELU/Probability/Gaussian/Arrays/GaussianProduct.lean) proves that the product of any finite family of Gaussian laws on a real separable Banach space with its Borel sigma-field is Gaussian. Degenerate factors are allowed. It applies Mathlib's [independent Gaussian family theorem](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Distributions/Gaussian/HasGaussianLaw/Independence.lean#L169-L187) to the evaluation maps. Each evaluation preserves its marginal law.

For square-integrable real functions of two coordinates under any finite product of probability measures, the covariance is zero at distinct indices and equals the marginal covariance at equal indices. The proof uses independence in the first case and change of variables in the second. In particular the product of standard real Gaussian distributions has identity covariance.

The [example](../../examples/GaussianProduct.lean) uses a rectangular array of independent Gaussian coordinates with arbitrary means and nonnegative variances. It checks both cases of the covariance formula. Native proofs by Codex, independent human review pending. Use `python3 scripts/check.py dev ELU.Probability.Gaussian.Arrays.GaussianProduct examples/GaussianProduct.lean` to check this family.
