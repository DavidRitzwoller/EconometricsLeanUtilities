# P106 · Independent copies in flat array coordinates

[Gaussian vectors and arrays](topics/arrays.md) · [`arrayCopies_quadratic`](../../ELU/Algebra/Matrices/ArrayCopies.lean)

## Statement

A block diagonal matrix indexed by a product of two finite types acts independently on each copy. A vector of Gaussian copies with common positive semidefinite covariance can be flattened measurably. Its exponential test integral is the one given by the block diagonal covariance.

## Proof blueprint

[ArrayCopies](../../ELU/Algebra/Matrices/ArrayCopies.lean) expands multiplication and the quadratic form by the outer index. For centering, the sum in each copy is zero. [FlatArrayLaw](../../ELU/Probability/Gaussian/Arrays/FlatArrayLaw.lean) relates flattening and unflattening, pulls back an event and evaluates the Gaussian exponential integral in the product coordinates.

## Example and review

The [example](../../examples/ArrayCopies.lean) shows that subtracting a separate intercept in each copy gives a zero weighted total. Run `python3 scripts/check.py dev examples/ArrayCopies.lean`.

Native proof. Development API. Independent review pending.
