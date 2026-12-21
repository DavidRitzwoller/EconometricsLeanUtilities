# P19 · Atomlessness by conditioning and Gaussian products

[Conditioning and independent inputs](topics/conditional.md) · [`ae_sum_ne_of_indep`](../../ELU/Probability/Distributions/Atomless.lean)

[Independent sections](../../ELU/Probability/Distributions/Atomless.lean) transfers an almost sure assertion for successive marginal laws to the original pair, using [Mathlib's measurable section criterion](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Measure/Prod.lean#L456-L458). Exceptional sets may depend on the first variable. Consequently a sum of independent real variables is atomless if one summand is atomless.

[Gaussian products](../../ELU/Probability/Gaussian/Arrays/GaussianAtomless.lean) proves that the product of a centered jointly Gaussian pair with positive marginal variances is atomless. The proof regresses the second coordinate on the first. Zero covariance gives independence by [Mathlib's Gaussian independence theorem](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Distributions/Gaussian/HasGaussianLaw/Independence.lean#L366-L373). With positive residual variance the conditional equation forbids at most one residual value when the first coordinate is nonzero. With zero residual variance the product is a nonzero multiple of a square. Each level then has at most two preimages.

The [example](../../examples/GaussianAtomless.lean) checks the singular case of identical factors and shows that a sum of independent standard Gaussian squares has no atoms. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev ELU.Probability.Gaussian.Arrays.GaussianAtomless examples/GaussianAtomless.lean`.
