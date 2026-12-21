# P42 · Mixing two copies of a Gaussian vector

[Gaussian vectors and arrays](topics/arrays.md) · [`gaussian_copies_indep_mix`](../../ELU/Probability/Gaussian/Arrays/GaussianCopies.lean)

## Statement and proof

[GaussianCopies](../../ELU/Probability/Gaussian/Arrays/GaussianCopies.lean) proves that $V-tU$ and $U+tV$ are independent for two independent copies of a Gaussian vector and every real $t$. The means can be nonzero and the covariance can be singular.

1. Map the product space to the product of the two Gaussian laws by [map_prod_map_of_aemeasurable](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Measure/Prod.lean). Use closure of Gaussian laws under products and continuous linear maps.
2. The mixed covariances vanish by independence of the copies. The two equal covariance terms have opposite coefficients. Apply [HasGaussianLaw.indepFun_of_covariance_eval](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Distributions/Gaussian/HasGaussianLaw/Independence.lean).

## Checks

[Example](../../examples/GaussianCopies.lean) repeats a single real Gaussian of arbitrary mean in both coordinates. Run `python3 scripts/check.py dev examples/GaussianCopies.lean`. Native proof. Development API. Independent review pending.
