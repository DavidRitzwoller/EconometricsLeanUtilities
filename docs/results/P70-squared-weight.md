# P70 · Gaussian products with squared weights

[Probability and moment inequalities](topics/inequalities.md) · [`GaussianVector.product_fourth_norm`](../../ELU/Probability/Gaussian/Moments/GaussianProductFourth.lean)

## Statement and proof

[GaussianProductFourth](../../ELU/Probability/Gaussian/Moments/GaussianProductFourth.lean) proves that a centered Gaussian with variance $v$ has eighth moment $105v^4$. A coordinate product of a centered Gaussian vector has fourth moment norm at most $4K^2$ when each marginal standard deviation is at most $K$.

1. Apply the [Gaussian moment recurrence](../../ELU/Probability/Gaussian/Moments/GaussianMoments.lean#L47) to the sixth moment. Bound the eighth moment norm by $2K$ and use [Hölder](../../ELU/Probability/Moments/MomentNorm.lean#L54).
2. [SquaredWeight](../../ELU/Probability/Moments/SquaredWeight.lean) uses Cauchy–Schwarz on the square of a weight $X$ and the power $R^q$ of a nonnegative perturbation. If the fourth moment norm of $X$ is at most $A$ and the norm of $R$ at order $2q$ is at most $B$, the weighted moment is at most $A^2B^q$. No independence is assumed.
3. Apply this estimate to order $2q$ to bound the second moment norm of $XR^q$. A pointwise bound affine in $R^q$ passes to a norm estimate by [monotonicity](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Function/LpSeminorm/LpNorm.lean#L227) and the triangle inequality.

The example uses a repeated Gaussian coordinate and an arbitrary dependent nonnegative perturbation.

## Checks

See the [example](../../examples/SquaredWeight.lean). Run `python3 scripts/check.py dev examples/SquaredWeight.lean`. Native proof. Development API. Independent review pending.
