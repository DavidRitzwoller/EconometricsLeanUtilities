# P52 · Moments of residual covariance changes

[Regression and projections](topics/regression.md) · [`GaussianVector.residual_moment`](../../ELU/Probability/Gaussian/Moments/ResidualMoment.lean)

## Statement and proof

For $X$ and $A$ as in [P50](P50-normalized-gaussian.md), suppose $A$ has zero row sums, diagonal entries at most $K$, and spectral upper bound $C$. Let $L$ be the matrix that subtracts the mean and removes the component along $X$. Then [GaussianVector.residual_moment](../../ELU/Probability/Gaussian/Moments/ResidualMoment.lean) proves that every entry of $LAL^T-A$ has all finite moments and its order $2q$ norm is bounded by $12CKq/(mc)$ for integers $q≥1$.

1. Bound the [direction coordinates](../../ELU/Algebra/Projections/DirectionNorm.lean) and the coordinates of their covariance image. Use [P31](P31-centered-covariance.md) for the cubic variance bound.
2. Write the [three terms](../../ELU/Probability/Gaussian/Moments/ResidualDirection.lean) of the covariance correction using those coordinates. Bound the quadratic term with the spectral bound. Apply [P51](P51-moment-norm.md) with order $2q$.
3. For centering in dimension $n≥2$, [CenteringSupport](../../ELU/Algebra/Projections/CenteringSupport.lean) supplies the trace $n-1$, the support identity and the lower bound. The general statement uses the matrix formula for $L$ for arbitrary $X$. Its interpretation as an orthogonal residual projection requires centered $X$.

## Checks

The [example](../../examples/ResidualMoment.lean) uses five independent normal coordinates and empirical centering. Run `python3 scripts/check.py dev examples/ResidualMoment.lean`. Native proof using L6. Development API. Independent review pending.
