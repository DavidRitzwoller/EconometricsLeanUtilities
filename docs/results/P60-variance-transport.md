# P60 · Transport of Gaussian event probabilities

[Gaussian comparison and perturbations](topics/comparison.md) · [`varianceProb_remainder`](../../ELU/Probability/Gaussian/Likelihood/VarianceTransport.lean)

## Statement and proof

Join two pairs of positive variances by an affine path. Assume that the absolute value of each velocity divided by its current variance is at most $M$ throughout. For a fixed measurable event with probability $F(t)$, put $T=\sqrt{dL}+L$, $B(t)=F(t)+\exp(-L)$ for $L\ge 1$. Then $B(t)\le B(0)\exp(8MT)$ and the reverse comparison holds for $0\le t\le1$. The absolute error in $F(1)-F(0)-F'(0)$ is at most $258M^2T^2B(0)\exp(8MT)$. For $d\ge1$ the unadjusted probability changes by at most $32M\sqrt d$.

1. [SegmentChange](../../ELU/Analysis/Differentiation/SegmentChange.lean) applies the [mean value bound on a segment](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Calculus/MeanValue.lean#L342) to a function, its logarithm and its first-order remainder.
2. [VariancePath](../../ELU/Probability/Gaussian/Likelihood/VariancePath.lean) verifies the relative speed condition from a common lower bound for the endpoints. Use [P59](P59-variance-event.md) with $L=1$ for a uniform derivative bound.
3. [VarianceTransport](../../ELU/Probability/Gaussian/Likelihood/VarianceTransport.lean) bounds the derivative of $\log B$ using P59, then uses the resulting bound on $B$ in the estimate of the second derivative.

The example moves the two variances in opposite directions.

## Checks

See the [example](../../examples/VarianceTransport.lean). Run `python3 scripts/check.py dev examples/VarianceTransport.lean`. Native proof. Development API. Independent review pending.
