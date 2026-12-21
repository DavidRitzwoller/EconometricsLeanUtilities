# P39 · Fejér law on the real line

[Normal approximation](topics/normal.md) · [`fejerLaw_cdf_add`](../../ELU/Analysis/Fourier/FejerLaw.lean)

Use $k(x) = \tfrac12\operatorname{sinc}^2(x/2)$ with $\operatorname{sinc}(0)=1$. Let $M$ be its total integral. Then $0<M<\infty$, and the probability law with density $k/M$ has distribution function satisfying
$$
F(x)-F(0) = \frac1M\int_0^1(1-u)\frac{\sin(ux)}{u}\,du.
$$
This is the triangular smoothing kernel of [Feller, volume II](L4-berry-esseen.md), XVI.3, pp. 536–538, at unit cutoff. No numerical value for $M$ is needed.

1. [FejerKernel](../../ELU/Analysis/Fourier/FejerKernel.lean) compares the kernel with [an integrable Cauchy envelope](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean#L282-L285). Positivity follows at zero by continuity. Direct integration shows that the triangular cosine integral equals the kernel, also at zero.
2. [FejerPrimitive](../../ELU/Analysis/Fourier/FejerPrimitive.lean) uses [differentiation under the integral](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Calculus/ParametricIntegral.lean#L572-L578) with majorant one and [the fundamental theorem of calculus](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L1151-L1154). The endpoint $u=0$ is excluded in the Lebesgue integral. The wave has absolute value at most $|x|$ throughout this frequency range.
3. [FejerLaw](../../ELU/Analysis/Fourier/FejerLaw.lean) constructs the measure, verifies its mass and derives the formula.

The [example](../../examples/FejerLaw.lean) uses oddness of the primitive to equate increments on opposite sides of the origin. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/FejerLaw.lean`.
