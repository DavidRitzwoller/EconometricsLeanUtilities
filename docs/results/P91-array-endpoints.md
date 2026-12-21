# P91 · Endpoint bounds for Gaussian event probabilities

[Gaussian comparison and perturbations](topics/comparison.md) · [`diagonalProb_endpoints`](../../ELU/Probability/Gaussian/Perturbation/Derivatives/DiagonalEndpoints.lean)

## Statement

Let $P(H)$ denote the probability of a fixed measurable event for $d$ independent Gaussian columns with mean zero and common row covariance $I+H$. Suppose that $H$ is real symmetric of order $n$ with eigenvalues bounded in absolute value by $r\le 3/4$. For $L\ge1$, write
$$
u=16r(\sqrt{dnL}+L),\qquad B=P(0)+P(H)+2e^{-L}.
$$
The [endpoint estimates](../../ELU/Probability/Gaussian/Perturbation/Derivatives/ArrayEndpoints.lean) give
$$
|P(H)-P(0)|\le eu B,\qquad
|P(H)-P(0)-S(H)|\le 3eu^2B.
$$
Here $S(H)$ is the integral of the centered Gaussian quadratic score over the event at identity. The separate bound on $S(H)$ holds for every $r\ge0$.

## Proof

1. [Diagonalize the direction](P87-gram-covariance-taylor.md) and add the floor $e^{-L}$ to the event probability along the segment. The [diagonal derivative estimates](P86-diagonal-covariance.md) give [relative bounds](../../ELU/Probability/Gaussian/Perturbation/Derivatives/DiagonalEndpoints.lean) by $u$ and $3u^2$.
2. For $u\le1$ [integrate the relative bound](../../ELU/Analysis/Inequalities/EndpointTaylor.lean) and apply the first and second order estimates on the segment. For $u\ge1$ use the two endpoint values and the derivative at zero.
3. [Linearity](../../ELU/Probability/Gaussian/Perturbation/Derivatives/ScoreLinear.lean) follows by summing integrable coordinate products and applying [linearity of the integral](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L238).

## Checks

See the [example](../../examples/ArrayEndpoints.lean). Run `python3 scripts/check.py dev examples/ArrayEndpoints.lean`. Native proof. Development API. Independent review pending.
