# P146 · Taylor bounds for quadratic characteristic functions

[Gaussian moments and quadratic forms](topics/gaussian-moments.md) · [`GaussianArray.arrayPhi_eq`](../../ELU/Probability/Gaussian/CharacteristicFunctions/QuadraticArrayLaw.lean)

## Statement

[ArrayScale.taylor](../../ELU/Probability/Gaussian/CharacteristicFunctions/ArrayTransformTaylor.lean) compares the transforms of a sum of independent Gaussian quadratic forms under two covariance matrices within entrywise distance r of a fixed reference. The remainder is bounded by twice the square of the column count times the square of the relative derivative bound, times r, the distance between the endpoints and the transform envelope. All three matrices may be singular. The linear functional is evaluated at the common reference.

[GaussianArray.arrayPhi_eq](../../ELU/Probability/Gaussian/CharacteristicFunctions/QuadraticArrayLaw.lean) identifies the product with a joint expectation. [arrayPhi_decay](../../ELU/Probability/Gaussian/CharacteristicFunctions/ArrayTransformDecay.lean) gives a sixteenth-power denominator once the number d of columns is at least 128 and the individual traces of the squared pencils are at least 32u/d.

## Proof blueprint

1. [Realize each vector](../../ELU/Probability/Gaussian/CharacteristicFunctions/QuadraticCharacteristic.lean) on a fixed Gaussian space. Use continuity of the covariance square root and [dominated convergence](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L469). Multiply the [squared determinant identities](L12-muirhead-quadratic.md).
2. [Differentiate the determinant along an affine segment](../../ELU/Probability/Gaussian/CharacteristicFunctions/QuadraticPencil.lean) and apply the [entry estimates](../../ELU/Probability/Gaussian/CharacteristicFunctions/PencilSlopeBound.lean). Use [P145](P145-determinant-slope.md) to differentiate the [product transform](../../ELU/Probability/Gaussian/CharacteristicFunctions/ArrayCharacteristic.lean) without choosing a complex logarithm.
3. [Bound the change of its derivative](../../ELU/Probability/Gaussian/CharacteristicFunctions/ArraySlopeBound.lean) and use the [segment mean value inequality](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Calculus/MeanValue.lean#L362) twice, first from the reference to a point on the segment and then between endpoints after subtracting the linear term.
4. Use the [trace lower bound](P144-square-characteristic.md) for each determinant and group columns before applying [Bernoulli’s inequality](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/Order/Ring/Pow.lean#L108).

Internal derivation. The example verifies cancellation of the linear term on opposite segments, and the squared transform for a Gaussian array.

## Related calculation

[SignCovariance](../../ELU/Probability/Gaussian/CharacteristicFunctions/SignCovariance.lean) defines conjugation by a real diagonal matrix and proves preservation of positive semidefiniteness. When its diagonal entries square to one, it also preserves entrywise absolute differences. A covariance neighborhood with an invariant center is therefore invariant under this change.

## Checks

See the [example](../../examples/ArrayTransformTaylor.lean). Run `python3 scripts/check.py dev examples/ArrayTransformTaylor.lean`. Native proof. Development API. Independent review pending.
