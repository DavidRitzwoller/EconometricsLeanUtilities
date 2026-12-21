# P144 · Squared transforms and determinant bounds

[Gaussian moments and quadratic forms](topics/gaussian-moments.md) · [`gaussian_square_characteristic`](../../ELU/Probability/Gaussian/CharacteristicFunctions/SquareCharacteristic.lean)

## Statement

[gaussian_square_characteristic](../../ELU/Probability/Gaussian/CharacteristicFunctions/SquareCharacteristic.lean) computes the square of the complex transform of a squared standard Gaussian variable for any real frequency. [quadraticDet_eq_prod](../../ELU/Probability/Gaussian/CharacteristicFunctions/QuadraticDeterminant.lean) expresses the determinant of the characteristic pencil as a product. The squared modulus is at least one plus four times the trace of the square of the matrix product.

## Proof blueprint

Combine the real density and the phase and use the [squared Gaussian integral](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean#L180). After [cyclic permutation](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/LinearAlgebra/Matrix/SchurComplement.lean#L412), evaluate the determinant in diagonal coordinates. Keep only the constant and linear terms in the product of the squared moduli. All omitted terms are nonnegative. See [L12](L12-muirhead-quadratic.md) for the Gaussian quadratic-form application.

The example deduces nonvanishing and translates a trace lower bound to the modulus.

## Checks

See the [example](../../examples/SquareCharacteristic.lean). Run `python3 scripts/check.py dev examples/SquareCharacteristic.lean`. Native proof. Development API. Independent review pending.
