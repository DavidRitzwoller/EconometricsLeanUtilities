# P47 · Centered Gaussian vectors

[Gaussian vectors and arrays](topics/arrays.md) · [`GaussianVector`](../../ELU/Probability/Gaussian/Arrays/GaussianVector.lean)

## Statement and proof

[GaussianVector](../../ELU/Probability/Gaussian/Arrays/GaussianVector.lean) records a joint Gaussian law on finitely many real coordinates, their zero means and their covariance matrix. A rectangular matrix maps the covariance by congruence. Covariance equality implies equality of laws even for singular matrices and different underlying probability spaces.

1. Embed a vector as a one-column Gaussian array, use the linear image theorem and extract the column.
2. Apply the result to a one-row matrix. Identify the resulting scalar Gaussian by its mean and variance.
3. Write any real continuous linear functional as a coordinate sum. Use [Mathlib characteristic function uniqueness](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Measure/CharacteristicFunction/Basic.lean) to compare the laws.

## Checks

The [example](../../examples/GaussianVector.lean) sums two independent standard Gaussian coordinates and interchanges them. Run `python3 scripts/check.py dev examples/GaussianVector.lean`. Native proof. Development API. Independent review pending.
