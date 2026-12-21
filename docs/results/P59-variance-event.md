# P59 · Likelihood differentiation of a Gaussian event

[Gaussian comparison and perturbations](topics/comparison.md) · [`hasDerivAt_scoreMean`](../../ELU/Probability/Gaussian/Likelihood/VarianceEvent.lean)

## Statement and proof

For the sample of [P57](P57-gaussian-variance-sample.md), let the variances follow affine paths with velocities $p,q$. At any point with $u,v>0$, put $X=Q_1/u-d$, $Y=Q_2/v-d$. Write $F$ for the probability of any fixed measurable event $A$. The score is $S=pX/(2u)+qY/(2v)$ and its derivative is $D=-(p/u)^2(X+d/2)-(q/v)^2(Y+d/2)$. Then $F'=E[1_A S]$ and $F''=E[1_A(S^2+D)]$.

1. [VarianceTilt](../../ELU/Probability/Gaussian/Likelihood/VarianceTilt.lean) factors the likelihood into a normalizer and a centered exponential tilt. The normalizer has derivative zero at the reference law.
2. [ExponentialTiltDerivative](../../ELU/Analysis/Differentiation/ExponentialTiltDerivative.lean) uses [P58](P58-quadratic-event-moment.md) and [dominated differentiation](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Calculus/ParametricIntegral.lean#L572) for fixed weights with all finite moments. [VarianceScore](../../ELU/Probability/Gaussian/Likelihood/VarianceScore.lean) gives the expectation derivative.
3. [ScoreRule](../../ELU/Analysis/Differentiation/ScoreRule.lean) adds the integrand derivative for linear combinations of fixed weights with differentiable coefficients. [VarianceEvent](../../ELU/Probability/Gaussian/Likelihood/VarianceEvent.lean) applies this to the changing score on $A$.
4. [VarianceScoreBound](../../ELU/Probability/Gaussian/Likelihood/VarianceScoreBound.lean) bounds the two derivatives by $8MTB$ and $258M^2T^2B$, respectively, where $M\ge\max(|p/u|,|q/v|)$ and $T,B$ are as in P58. The bounds include zero event probability.

The example compares the two sums of squares as one variance increases and the other decreases.

## Checks

See the [example](../../examples/VarianceEvent.lean). Run `python3 scripts/check.py dev examples/VarianceEvent.lean`. Native proof. Development API. Independent review pending.
