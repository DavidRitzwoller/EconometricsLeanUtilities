# P57 · Likelihoods for Gaussian variance changes

[Gaussian comparison and perturbations](topics/comparison.md) · [`integral_varianceSample_change`](../../ELU/Probability/Gaussian/Likelihood/GaussianVarianceSample.lean)

## Statement and proof

For $d$ independent pairs of independent centered normals with variances $u,v>0$, change the variances to $s,t>0$. Write $Q_1,Q_2$ for the sums of squares. The log likelihood ratio is the sum of the two contributions $[d(\log u-\log s)+(1/u-1/s)Q_1]/2$ and its counterpart for the other coordinate.

1. [ProductDensity](../../ELU/Probability/Gaussian/Likelihood/ProductDensity.lean) proves the finite product density formula from measurable rectangles and the [integral of a product on a product space](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Pi.lean#L109).
2. [GaussianVarianceDensity](../../ELU/Probability/Gaussian/Likelihood/GaussianVarianceDensity.lean) divides the [Gaussian densities](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Distributions/Gaussian/Real.lean#L49) and combines the two independent coordinates.
3. [GaussianVarianceSample](../../ELU/Probability/Gaussian/Likelihood/GaussianVarianceSample.lean) takes products across observations and transfers real integrals to the reference law.
4. [GaussianVarianceMGF](../../ELU/Probability/Gaussian/Likelihood/GaussianVarianceMGF.lean) uses variances $u/(1-2a),v/(1-2b)$ to find the log transform of $(Q_1/u-d,Q_2/v-d)$. This is $d[\chi(a)+\chi(b)]$ for $a,b<1/2$, where $\chi(a)=-a-\log(1-2a)/2$. Bound $\chi(a)$ by $4a^2$ for $|a|\le 1/4$.

The example changes the variances from $(1,1)$ to $(2,1/2)$. The logarithmic terms cancel.

## Checks

See the [example](../../examples/GaussianVarianceSample.lean). Run `python3 scripts/check.py dev examples/GaussianVarianceSample.lean`. Native proof. Development API. Independent review pending.
