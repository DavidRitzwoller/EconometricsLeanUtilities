# P128 · Fourth moment of a Gaussian quadratic form

## Statement and proof blueprint

For a centered Gaussian vector X with covariance M and symmetric A,
the fourth moment of XᵀAX − tr(AM) is bounded by 15 times
the square of 2 tr(AMAM). No condition number bound is needed.

[QuadraticSpectrum](../../ELU/Probability/QuadraticSpectrum.lean)
diagonalizes S A S with S the positive semidefinite square root of M.
Apply the resulting factor to an independent standard Gaussian vector.
The centered form is a sum of weighted, centered unit Gaussian squares.
[GaussianSquareFourth](../../ELU/Probability/GaussianSquareFourth.lean)
uses the scalar Gaussian moment recursion through order eight.
[IndependentFourth](../../ELU/Probability/IndependentFourth.lean)
expands the fourth power of a sum. The mixed term is six times
the product of variances. Induct on the finite set of labels.
[GaussianQuadraticFourth](../../ELU/Probability/GaussianQuadraticFourth.lean)
transports the moment and variance by equality of laws, using
[P127](P127-gaussian-quadratic.md) for the variance formula.

## Sources

Native derivation using [the Gaussian moment recursion](../../ELU/Probability/GaussianMoments.lean#L47),
[orthogonal diagonalization](../../ELU/Probability/GaussianRotation.lean#L37)
and [Mathlib's variance under identical distributions](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/IdentDistrib.lean#L305).

## Checks

See the [example](../../examples/GaussianQuadraticFourth.lean). Run `python3 scripts/check.py dev examples/GaussianQuadraticFourth.lean`. Native proof. Development API. Independent review pending.
