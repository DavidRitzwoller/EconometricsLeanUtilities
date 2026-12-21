# P168 · Independent random Gram projection

[Gaussian vectors and arrays](topics/arrays.md) · [`GaussianArray.empiricalMSE_projection_rate`](../../ELU/Statistics/Covariance/GramProjectionRate.lean)

## Statement

Given two independent inputs and a nonnegative measurable loss, suppose that for almost every first input the section in the second is integrable and its integral is bounded by the same constant. Then the joint loss is integrable with the same expectation bound. In particular, the [fixed projection bound](P167-gram-second-moment.md) holds for a projection chosen independently of the Gaussian array, subject to the same bounds almost surely. For the [empirical mean squared error](P164-empirical-transfer.md) of row scores averaged over columns, divide by the squared numbers of rows and columns.

For unit row variances, a row operator norm at most `n W`, a column covariance of squared Frobenius norm at most `d U`, and removal of at most `r` orthogonal directions, the bound is `9r U (W/d + 2 W²)`. This follows by applying Cauchy–Schwarz to the trace and using `1 ≤ d`.

## Proof and sources

Use the product law and [the criterion for product integrability](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Prod.lean#L232). Nonnegativity lets the upper bound control the integral of the norm. Apply Fubini and evaluate the conditional sections. The normalization counts ordered pairs, including the diagonal.

## Declarations

[Independent losses](../../ELU/Probability/Moments/IndependentNonnegative.lean), [normalized Gram matrices](../../ELU/Statistics/Covariance/IndependentGramProjection.lean), [rate](../../ELU/Statistics/Covariance/GramProjectionRate.lean).

## Checks

See the [example](../../examples/IndependentGramProjection.lean), [rate](../../ELU/Statistics/Covariance/GramProjectionRate.lean). Run `python3 scripts/check.py dev examples/IndependentGramProjection.lean`. Native proof. Development API. Independent review pending.
