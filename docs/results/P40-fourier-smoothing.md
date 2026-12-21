# P40 · Fourier smoothing for normal approximation

[Normal approximation](topics/normal.md) · [`gaussian_fourier_smoothing`](../../ELU/Analysis/Fourier/FourierSmoothing.lean)

Let $\mu$ be a law on the real line with finite first absolute moment and $\gamma$ the standard Gaussian. Suppose $g$ is nonnegative and integrable, and the characteristic functions differ by at most $t g(t)$ for $0<t\le T$ with $T>0$. For a universal $a>0$ their CDFs differ at every point by at most
$$
2 \int_{\mathbb R} g(t)\,dt / M + 16a/T,
$$
where $M$ is the unnormalized [Fejér kernel mass](P39-fejer-law.md). With a bound $r t^3 e^{-bt^2}$ on the characteristic functions' difference, $r\ge 0$ and $b>0$, the CDF error is at most $C_b(r+1/T)$.

## Proof blueprint

The argument follows [Feller, volume II](L4-berry-esseen.md), XVI.3, Lemmas 1–2, pp. 536–538, equations (3.1)–(3.13). We need the Gaussian target only, allow atoms in the first law and leave numerical constants unspecified. The proof integrates the kernel primitive directly.

1. [NoiseTail](../../ELU/Asymptotics/NormalApproximation/NoiseTail.lean) uses the nonnegative penalty estimate in [P9](P9-martingale-approximation.md). Take twice the indicator of a tail with probability at most a quarter. The center interval exists for any probability law.
2. [CharacteristicSine](../../ELU/Analysis/Fourier/CharacteristicSine.lean) compares translated sine integrals using the imaginary parts of rotated characteristic functions. The translation phase has unit norm.
3. [FejerSmoothing](../../ELU/Analysis/Fourier/FejerSmoothing.lean) writes a smoothed CDF as an integral of translated primitives by [Fubini's theorem](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Prod.lean#L482-L484). The first absolute moment gives the integrable majorant. [FejerComparison](../../ELU/Analysis/Fourier/FejerComparison.lean) cancels the cutoff by [linear change of scale](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Measure/Haar/NormedSpace.lean#L154-L157).
4. [FourierSmoothing](../../ELU/Analysis/Fourier/FourierSmoothing.lean) removes the scaled noise. [CubicSmoothing](../../ELU/Asymptotics/NormalApproximation/CubicSmoothing.lean) integrates the [damped quadratic majorant](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean#L100-L104).

The [example](../../examples/FourierSmoothing.lean) applies the estimate to a unit atom at zero, checking the cutoff envelope against the exact characteristic functions. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/FourierSmoothing.lean`.
