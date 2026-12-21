# P41 · Derivatives of mixed affine moments

[Probability and moment inequalities](topics/inequalities.md) · [`hasDerivAt_affine_product_moment`](../../ELU/Probability/Moments/AffineProductMoment.lean)

## Statement and proof

On a finite measure space, suppose each real coefficient and the weight have every finite moment. The derivative at zero of the expected weighted product of affine functions equals the sum of the mixed moments with one intercept replaced by its slope. Dependence is unrestricted. The empty product has derivative zero.

1. [AllMoments](../../ELU/Probability/Moments/AllMoments.lean) uses [Mathlib Hölder](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Function/LpSeminorm/CompareExp.lean) at doubled exponents for products. Gaussian variables satisfy the hypothesis by [HasGaussianLaw.memLp](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Distributions/Gaussian/HasGaussianLaw/Basic.lean).
2. [AffineProductMoment](../../ELU/Probability/Moments/AffineProductMoment.lean) expands one factor into an intercept and a slope. Absorb each into the weight, integrate by linearity and use the ordinary product rule at zero. Induct on the remaining factors.

## Checks

[Example](../../examples/AffineProductMoment.lean) uses one Gaussian draw for all intercepts, slopes and the weight. Run `python3 scripts/check.py dev examples/AffineProductMoment.lean`. Native proof. Development API. Independent review pending.
