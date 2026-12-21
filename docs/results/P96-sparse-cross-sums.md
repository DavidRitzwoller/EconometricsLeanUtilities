# P96 · Cancellation in four-index averages

[Finite sums, matrices and inequalities](topics/support.md) · [`quadAverage_free_right`](../../ELU/Algebra/FiniteSums/QuadCancellation.lean)

## Statement

For a finite index set, an unrestricted average over two ordered pairs vanishes if a centered factor carries an index absent from the remaining coefficient. A finite average that vanishes almost everywhere also vanishes after termwise integration, assuming integrability. A separate identity averages the sum of the four cross weights.

## Proof blueprint

[QuadCancellation](../../ELU/Algebra/FiniteSums/QuadCancellation.lean) moves the sum on a free index inside and uses centering. [QuadCross](../../ELU/Algebra/FiniteSums/QuadCross.lean) expands the four possible cross positions and counts their completions. [QuadIntegral](../../ELU/Algebra/FiniteSums/QuadIntegral.lean) commutes the finite sums with expectation before applying the almost-everywhere identity.

## Mathlib inputs

[linearity of finite sums under the integral](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean)

## Example and review

The [example](../../examples/QuadCancellation.lean) uses a cost that depends on two of the four indices. Run `python3 scripts/check.py dev examples/QuadCancellation.lean`.

Native proof. Development API. Independent review pending.
