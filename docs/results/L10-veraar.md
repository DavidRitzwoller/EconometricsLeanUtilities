# L10 · Even Gaussian covariance contraction

[Gaussian chaos and covariance contractions](topics/chaos.md) · [`even_gaussian_contraction`](../../ELU/Literature/Veraar/Theorem.lean)

## Source and scope

Mark Veraar (2009), [Correlation inequalities and applications to vector-valued Gaussian random variables and fractional Brownian motion](https://doi.org/10.1007/s11118-009-9118-8), *Potential Analysis* 30, 341–370. Checked the [author version, p. 7](https://fa.ewi.tudelft.nl/~veraar/research/papers/Gebelein.pdf#page=7), Corollary 3.5, equation (3.9). This is the finite-dimensional real scalar case with standard marginal covariances.

## Statement correspondence

The [statement](../../ELU/Literature/Veraar/Statement.lean) is `EvenGaussianContraction Ω I J`. The [endpoint](../../ELU/Literature/Veraar/Theorem.lean) has type

```lean
theorem even_gaussian_contraction (Ω I J : Type*) [MeasurableSpace Ω]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] : EvenGaussianContraction Ω I J
```

The marginal laws are standard products and the pair is jointly centered Gaussian. Both real $L^2$ functions are centered by orthogonality to the unit exponential. Either function may be even, understood as equality in $L^2$ after reflection. The source correlation equals the Euclidean operator norm of $S$ in these coordinates. For any nonnegative upper bound $r$ on that norm, the absolute joint expectation is at most $r^2\|f\|_2\|g\|_2$. This includes perfect correlation and zero correlation.

## Proof blueprint

1. [P83](P83-gaussian-coefficients.md) gives zero coefficients at degrees zero and one on the centered even side.
2. Apply the [Janson pairing](L9-janson.md) and [tensor contraction](P82-tensor-transfer.md) from degree two. Cauchy–Schwarz gives the bound with constant one. This uses the same orthogonal expansion as the general Gaussian transfer formula.
3. For an even left argument interchange the two vectors and transpose the cross block. Its Euclidean bound is unchanged.

## Verification and review

The [example](../../examples/Veraar.lean) checks the full signature and a symmetrized exponential against a centered ordinary exponential at an operator norm bound of one half. Run `python3 scripts/check.py dev examples/Veraar.lean`. Native proof. Source and specialization compared by Codex. Independent review pending. Development API.
