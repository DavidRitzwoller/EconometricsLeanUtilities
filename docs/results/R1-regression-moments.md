# Finite regression and conditional moments

[Regression and projections](topics/regression.md) · [`fwl_minimizes`](../../ELU/Algebra/FWL.lean)

## Mathematical contract

The regression interface concerns real observations indexed by `Fin n`, an intercept, and two scalar regressors. Centering removes the arithmetic sample mean. Residualization removes the centered first-regressor component from the centered second regressor. The exact FWL formulas give the three unique least-squares coefficients when both the centered first-regressor sum of squares and the residualized second-regressor sum of squares are strictly positive.

The normal-equation results also apply to singular designs. They prove global minimization and characterize equal losses by equal fitted values, without asserting unique coefficients. Score identities express the second-regressor coefficient error relative to arbitrary reference coefficients as a residualized score divided by residual variation. The normalized identities preserve the exact common `n⁻²` factor. These deterministic identities impose no mean-zero, exogeneity, or stochastic model premise.

The conditional-moment interface proves finite sample-mean and centering compatibility with conditional expectation, the zero conditional mean of a conditional-expectation error, conditional Cauchy–Schwarz, orthogonal variance decomposition, and identification of expected conditional variance with expected squared conditional-mean error. Independence makes conditional variance constant. A final comparison removes that constant weight when its actual variance is strictly positive.

## Usage

See [centering](../../examples/Centering.lean), [residualization](../../examples/Residualization.lean), [least squares](../../examples/LeastSquares.lean), [FWL](../../examples/FWL.lean) and [score identities](../../examples/ScoreIdentity.lean). For conditional moments see [conditional expectation](../../examples/ProbabilityConditionalExpectation.lean), [conditional variance](../../examples/ProbabilityConditionalVariance.lean) and [independence](../../examples/ProbabilityIndependentVariance.lean).

The original release checks are archived with the tagged source. Independent mathematical review remains open.
