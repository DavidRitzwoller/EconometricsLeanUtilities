# P49 · Coordinate derivatives of quadratics and power moments

[Probability and moment inequalities](topics/inequalities.md) · [`hasDerivAt_quadratic_coordinate`](../../ELU/Analysis/Differentiation/QuadraticDerivative.lean)

## Statement and proof

For a fixed real symmetric matrix the derivative of its quadratic form in coordinate $i$ is twice coordinate $i$ of its product with the vector. For a finite measure, a weight and finitely many coordinates with all finite moments, the integral of the weight times a positive integral power of a linear form has the coordinate derivative given by the ordinary power rule under the integral.

1. Apply the product rule to the two [linear factors](../../ELU/Analysis/Differentiation/QuadraticDerivative.lean) and use symmetry.
2. Use [P41](P41-affine-product-moment.md) with a repeated factor to obtain the [power identity](../../ELU/Analysis/Differentiation/PowerMomentDerivative.lean). Apply it with the linear form and one of its coordinates.

## Checks

The [example](../../examples/PowerMomentDerivative.lean) specializes to the fourth moment and the squared length in three dimensions. Run `python3 scripts/check.py dev examples/PowerMomentDerivative.lean`. Native proof. Development API. Independent review pending.
