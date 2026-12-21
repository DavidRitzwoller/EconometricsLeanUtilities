# P93 · Changing both margins of paired Gaussian arrays

[Gaussian comparison and perturbations](topics/comparison.md) · [`SpectralLower.marginal_variation`](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/MarginalVariation.lean)

## Statement

Let the joint covariance of two $n$-row blocks with marginal covariances $A,B$ and cross block $R$ be bounded below by $cI$ for $c>0$. Let $\|R\|_{\rm op}\le r$. For two fixed even events on arrays of $d$ independent Gaussian columns, write $\Psi(H,K)$ for the indicator covariance at margins $A+a(I+H)$ and $B+a(I+K)$, with cross block $R$ unchanged.

Assume [P92](P92-gaussian-smoothing.md) in each margin with the same $a,b,L,p$ and write $u=16nb(\sqrt{dnL}+L)$. The [expansion](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/MarginalVariation.lean) has linear term $T$ equal to the sum of the two [score contributions](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/MarginalScore.lean). For $\Delta=\Psi(H,K)-\Psi(0,0)$,
$$
|\Delta|\le 8e(r/c)^2up,\qquad
|\Delta-T|\le(24e+16e^2)(r/c)^2u^2p.
$$

## Proof

1. Center [square integrable functions](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/GaussianFunctional.lean) and apply [Veraar's even-function inequality](L10-veraar.md). [Whitening the two blocks](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/PairedFunctional.lean) gives the factor $(r/c)^2$.
2. [Add independent Gaussian noise](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/PairedNoise.lean) in each margin. Conditional on the shared array, the event indicators are independent. [Integrate their conditional probabilities](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/PairedConvolution.lean) using [Fubini's theorem](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Prod.lean#L443).
3. [Expand by bilinearity](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/FunctionalDifference.lean). The remainder consists of each marginal remainder paired with the opposite initial probability and the covariance of the two changes. [Bound all three terms](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/FunctionalVariation.lean) with Step 1 and P92. Each pair contains at least one even function.

## Checks

See the [example](../../examples/MarginalVariation.lean). Run `python3 scripts/check.py dev examples/MarginalVariation.lean`. Native proof. Development API. Independent review pending.
