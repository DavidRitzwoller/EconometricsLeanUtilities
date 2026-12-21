# P66 · A conditional standard deviation comparison

[Conditioning and independent inputs](topics/conditional.md) · [`sqrt_variance_components`](../../ELU/Probability/Conditional/VarianceComponents.lean)

## Statement and proof

For square-integrable real variables $X,Y$ on one probability space and a sub-$\sigma$-algebra $\mathcal G$, [VarianceComponents](../../ELU/Probability/Conditional/VarianceComponents.lean) bounds the standard deviation of $X$ by the sum of the standard deviation of $Y$, the second moment norm of $E[X\mid\mathcal G]-E[Y\mid\mathcal G]$, and the square root of $E[\operatorname{Var}(X\mid\mathcal G)]$.

1. Center $X$ at the mean of $Y$. Use [the variance bound by the second moment](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Variance.lean#L368) and the triangle inequality in the second moment norm.
2. Apply this comparison to the conditional expectations. The [law of total variance](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/CondVar.lean#L141) applied to $Y$ bounds the standard deviation of its conditional mean by that of $Y$.
3. Apply the same identity to $X$ and use the square root bound for a sum of nonnegative numbers. The conditional variance integrates to the second moment of the conditional residual.

The example eliminates the middle term under almost sure equality of the two conditional means.

## Checks

See the [example](../../examples/VarianceComponents.lean). Run `python3 scripts/check.py dev examples/VarianceComponents.lean`. Native proof. Development API. Independent review pending.
