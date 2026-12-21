# P46 · Covariance entries and changes of product variance

[Gaussian vectors and arrays](topics/arrays.md) · [`product_variance_factor_ratio`](../../ELU/Algebra/Matrices/CovarianceEntries.lean)

## Statement and proof

[CovarianceEntries](../../ELU/Algebra/Matrices/CovarianceEntries.lean) bounds the absolute value of a covariance by the average of the two diagonal entries.

1. Evaluate the quadratic form on the sum and difference of coordinate vectors using [Mathlib positive semidefiniteness](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/LinearAlgebra/Matrix/PosDef.lean). This includes a repeated index.
2. For distinct indices subtract a scalar multiple of the identity using a lower quadratic bound and the double sum identity in [P21](P21-gaussian-contrasts.md).
3. For a unit-diagonal comparison pair with covariance $x$, suppose $|x|\le1$ and $|a-1|,|b-1|,|r-x|\le e\le1$. Bound the difference of the [P43](P43-gaussian-product-third.md) factors $ab+r^2$ and $1+x^2$ by $6e$ using the difference of squares. If $e\le 1/2$, the ratio lies in $[1/8,8]$ and differs from one by at most $6e$.

## Checks

[Example](../../examples/CovarianceEntries.lean) uses the identity matrix and a one-parameter change of all three entries. Run `python3 scripts/check.py dev examples/CovarianceEntries.lean`. Native proof. Development API. Independent review pending.
