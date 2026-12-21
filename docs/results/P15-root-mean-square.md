# P15 · Root mean squared error and bias

[Statistical decision theory](topics/decision.md) · [`mse_eq_sq_bias_add_variance`](../../ELU/Statistics/Decision/RootMeanSquare.lean)

## Statement and proof

For a real square-integrable random variable $X$ on any probability space and deterministic real numbers $a,b$, [RootMeanSquare](../../ELU/Statistics/Decision/RootMeanSquare.lean) proves
$$
\mathbb E[(X-a)^2]=\mathbb E[X-a]^2+\operatorname{Var}(X)
$$
and
$$
\left|\sqrt{\mathbb E[(X-a)^2]}-|b|\right|
\leq \sqrt{\operatorname{Var}(X)}+|\mathbb E[X-a]-b|.
$$

The first identity applies Mathlib's `ProbabilityTheory.variance_eq_sub` to the error and `variance_sub_const` to the estimator. The root mean squared error lies between the absolute bias and the absolute bias plus the standard deviation. The reverse triangle inequality gives the second bound. Both constants are one. No positivity condition on the bias or nondegeneracy of the law is required.

## Related calculation

The same module proves `mean_square_change`. For square-integrable real random variables, $E[(X-Y)^2]\le2(\operatorname{Var}(X)+\operatorname{Var}(Y))+(EX-EY)^2$. Expand the variance of the difference and use the nonnegativity of the variance of the sum. This leaves coefficient one on the squared mean change.

## Use and review

The [example](../../examples/RootMeanSquare.lean) discharges square integrability for any real Gaussian distribution, including zero variance, and evaluates its moments. These are elementary native results using Mathlib's [variance identities](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Variance.lean#L251-L280). The application must justify any normalization separately.

Proofs written by Codex. Independent human review pending. Run `python3 scripts/check.py dev ELU.Statistics.Decision.RootMeanSquare examples/RootMeanSquare.lean` for the focused check.
