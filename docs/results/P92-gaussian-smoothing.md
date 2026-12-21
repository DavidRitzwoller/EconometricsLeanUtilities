# P92 · Second moment bounds for Gaussian smoothing

[Gaussian comparison and perturbations](topics/comparison.md) · [`secondBound_smoothedEvent`](../../ELU/Probability/Gaussian/Perturbation/Smoothing/NoiseMoments.lean)

## Statement

Let $X$ be a centered Gaussian array of $d$ independent columns with row covariance $A$. For $a\ge0$ let $F_H(x)$ be the probability of a fixed measurable event at $x+\sqrt a\,Z$, where $Z$ has independent Gaussian columns of covariance $I+H$. Write $S_H(x)$ for the score integral over this translated event at $H=0$, in the direction $H$.

Assume that $H$ is symmetric of order $n$, $|H_{ij}|\le b$, and $nb\le3/4$. Suppose $L\ge1$, $e^{-L}\le p$ and the event probabilities with row covariances $A+aI$ and $A+a(I+H)$ are at most $p$. Put $u=16nb(\sqrt{dnL}+L)$. The [bounds](../../ELU/Probability/Gaussian/Perturbation/Smoothing/NoiseVariation.lean) in the law of $X$ are
$$
\|F_0\|_2,\|F_H\|_2\le\sqrt p,\quad \|S_H\|_2\le u\sqrt p,\quad
\|F_H-F_0\|_2\le4eu\sqrt p,\quad
\|F_H-F_0-S_H\|_2\le12eu^2\sqrt p.
$$

## Proof

1. Use [canonical coordinates](../../ELU/Probability/Gaussian/Perturbation/Smoothing/CanonicalArray.lean) and [add independent Gaussian noise](../../ELU/Probability/Gaussian/Perturbation/Smoothing/ArrayNoise.lean) under the [Gaussian product law](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Distributions/Gaussian/Basic.lean#L251).
2. The [translated event and score](../../ELU/Probability/Gaussian/Perturbation/Smoothing/NoiseEvent.lean) are measurable. [Integrating](../../ELU/Probability/Gaussian/Perturbation/Smoothing/NoiseMoments.lean) over the shared array gives the endpoint probability. Each conditional probability is between zero and one, so its second moment is bounded by its mean.
3. Apply [P91](P91-array-endpoints.md) pointwise. Use the [triangle inequality and monotonicity](../../ELU/Probability/Gaussian/Perturbation/Smoothing/SecondBound.lean) with the two endpoint norms and $e^{-L}\le\sqrt p$.

## Checks

See the [example](../../examples/NoiseVariation.lean). Run `python3 scripts/check.py dev examples/NoiseVariation.lean`. Native proof. Development API. Independent review pending.
