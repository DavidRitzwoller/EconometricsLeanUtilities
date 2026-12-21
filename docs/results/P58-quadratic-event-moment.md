# P58 · Event moments from a local quadratic MGF

[Probability and moment inequalities](topics/inequalities.md) · [`LocalQuadraticMGF.event_second`](../../ELU/Probability/Moments/QuadraticEventMoment.lean)

## Statement and proof

Suppose $E\exp(tX)\le\exp(4dt^2)$ with finite exponential moments for $|t|\le1/4$. For any event $A$ and $L\ge1$, set $T=\sqrt{dL}+L$ and $B=P(A)+e^{-L}$. Then $E[1_A|X|]\le8TB$ and $E[1_AX^2]\le128T^2B$.

1. [LocalQuadraticMGF](../../ELU/Probability/Moments/LocalQuadraticMGF.lean) uses [Mathlib's exponential integrability result](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/IntegrableExpMul.lean#L527) to obtain finite moments. Bound the absolute exponential by the sum of the two signed exponentials. A square-integrable envelope follows for a pair of statistics, without independence.
2. [QuadraticEventMoment](../../ELU/Probability/Moments/QuadraticEventMoment.lean) chooses $t=L/(4T)$. Since $4dt^2\le L$, the integral of $\exp(t|X|-2L)$ is at most $2e^{-L}$. Split at $t|X|=2L$ and dominate the excess using this exponential.
3. [GaussianChiControl](../../ELU/Probability/Gaussian/Concentration/GaussianChiControl.lean) applies [P57](P57-gaussian-variance-sample.md) to each centered sum of squares. The example treats a joint event of probability at most $e^{-L}$.

## Checks

See the [example](../../examples/QuadraticEventMoment.lean). Run `python3 scripts/check.py dev examples/QuadraticEventMoment.lean`. Native proof. Development API. Independent review pending.
