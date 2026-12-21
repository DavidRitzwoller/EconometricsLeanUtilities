# P83 · Homogeneous Gaussian coefficients

[Gaussian chaos and covariance contractions](topics/chaos.md) · [`gaussianCoeff_parseval`](../../ELU/Probability/Gaussian/Chaos/GaussianCoefficients.lean)

## Statement and proof

[**GaussianCoefficients**](../../ELU/Probability/Gaussian/Chaos/GaussianCoefficients.lean) matches the real Gaussian exponentials in [P81](P81-wick-exponential.md) with the pure exponential tensors in [P82](P82-tensor-transfer.md). Their Gram matrices agree. Extend isometrically from the total generating family. The [direct sum inner product](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/InnerProductSpace/l2Space.lean) gives Parseval. Degree zero is the mean times the unit tensor. Reflection acts by $(-1)^m$ in degree $m$, so every odd coefficient of an even $L^2$ function vanishes.

[**StandardCoupling**](../../ELU/Probability/Gaussian/Chaos/StandardCoupling.lean) allows arbitrary finite dimensions, with measurable vectors and a centered jointly Gaussian law with diagonal blocks equal to the identity. The cross block $S$ is a contraction by positivity of the variance at $(-St,t)$. The real exponential vectors have cross moment $\exp(s^\top St)$. Equal vectors are allowed. See [Gaussian vector identification](../../ELU/Probability/Gaussian/Arrays/GaussianVector.lean).

## Related calculation

[ProjectedChaos](../../ELU/Probability/Gaussian/Chaos/ProjectedChaos.lean) applies the tensor power of a rectangular linear map to each homogeneous coefficient. For a contraction the coefficient norm is at most the original function's second-moment norm. On a Wick exponential, its image is the pure tensor of the transformed parameter. Both statements follow by composing the coefficient and tensor identities.

## Checks

See the [example](../../examples/GaussianCoefficients.lean). Run `python3 scripts/check.py dev examples/GaussianCoefficients.lean`. Native proof. Development API. Independent review pending.
