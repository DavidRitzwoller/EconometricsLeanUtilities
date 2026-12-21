# P137 · Quadratic mixtures and weighted contrasts

## Statement

[MatrixChoice.variance_decomposition](../../ELU/Probability/QuadraticMixture.lean) splits the variance of a quadratic form into the variance of the trace and the expected conditional quadratic variance. The matrix is a finite-valued measurable symmetric choice independent of a centered Gaussian vector.

[expected_contrastLoss](../../ELU/Probability/ContrastLoss.lean) controls a scalar error and weighted contrasts against a common reference under separate second-moment bounds. The deterministic inequality uses a positive common lower bound on the denominators. [grid_moment_bound](../../ELU/Probability/GridMoment.lean) gives one multiplier over a fixed finite grid and permits a prescribed multiplier for a second component.

## Proof blueprint

Use the finite-choice formulas and [the second-moment identity](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Variance.lean#L251) for the Gaussian calculation. Bound a squared contrast by twice the sum of squared terms, then exchange the finite average and expectation. The grid result combines Markov's inequality with the finite union bound. The grid size remains fixed but the dimension in the contrast may vary.

The proofs are internal. The example specializes the variance decomposition to random coordinate selection and checks the weighted bound when all auxiliary contrasts coincide.

## Checks

See the [example](../../examples/QuadraticMixture.lean). Run `python3 scripts/check.py dev examples/QuadraticMixture.lean`. Native proof. Development API. Independent review pending.
