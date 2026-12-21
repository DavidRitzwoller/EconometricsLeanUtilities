# P55 · Linear expansion and weighted remainders for geometric means

[Finite sums, matrices and inequalities](topics/support.md) · [`geometric_mean_remainder`](../../ELU/Analysis/Inequalities/GeometricMeanExpansion.lean)

## Statement and proof

Let the starting variances $u,v$ be within $D≤1/2$ of one. Suppose $x,y$ are nonnegative with $|x-u|,|y-v|≤R$. The [geometric mean expansion](../../ELU/Analysis/Inequalities/GeometricMeanExpansion.lean) gives
$$
\left|\sqrt{xy}-\sqrt{uv}-\frac{x-u+y-v}{2}\right|≤8DR+8R^2.
$$
The new variances may vanish. If $D,R≤1/4$, the starting correlation is at most one in absolute value and the covariance changes by at most $R$, the sum of the absolute changes in scale and correlation is at most $17R$.

1. Subtract the arithmetic mean from the geometric mean. Express the remainder as minus half the squared difference of the square roots. Subtract two such remainders and factor the difference of squares.
2. Rationalize the changes of square roots. The starting square roots are bounded below by $1/2$. For the [correlation estimate](../../ELU/Analysis/Inequalities/ParameterPerturbation.lean) the new scale is also at least $1/2$. Bring the two normalized covariance terms to a common denominator.
3. For a random perturbation use [WeightedRemainder](../../ELU/Analysis/Inequalities/WeightedRemainder.lean) to bound the weighted expectation by the first two weighted moments. The helper results on scaling and square roots preserve [all finite moments](P41-affine-product-moment.md) on finite measure spaces.

## Checks

The [examples](../../examples/GeometricMeanExpansion.lean) cover opposite changes, simultaneous changes in covariance and variance, and weighting by the argument itself. Run `python3 scripts/check.py dev examples/GeometricMeanExpansion.lean`. Native proof. Development API. Independent review pending.
