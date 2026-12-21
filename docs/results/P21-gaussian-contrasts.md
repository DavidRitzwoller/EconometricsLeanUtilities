# P21 · Positive covariance, regression and Gaussian contrasts

[Regression and projections](topics/regression.md) · [`residualCov_upper`](../../ELU/Algebra/Projections/ResidualCovariance.lean)

[Residual covariance](../../ELU/Algebra/Projections/ResidualCovariance.lean) considers a symmetric matrix with leading diagonal entry one. The full quadratic form is the quadratic form of the Schur complement plus the square of the leading coordinate shifted by the scalar product of the remaining coordinates with the off-diagonal first row. Choose the leading coordinate to cancel that scalar product to obtain the lower spectral bound. Choose zero to obtain the upper bound. The bounds carry over with the same constants. A positive lower constant gives positive definiteness.

[Gaussian contrasts](../../ELU/Probability/Gaussian/Arrays/GaussianContrasts.lean) uses [Mathlib's formula for the variance of a linear combination](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Variance.lean#L320-L329). With positive definite covariance a nonzero contrast has positive variance. The [atomlessness lemma](P19-gaussian-atomless.md) makes every difference between distinct coordinates nonzero almost surely. With three or more coordinates a finite intersection then gives positive centered sum of squares and nonzero [residual projection rows](R2-residual-projection.md).

The [examples](../../examples/GaussianContrasts.lean) prove the claim for three independent Gaussian measurements and evaluate the Schur complement identity for three auxiliary coordinates. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/GaussianContrasts.lean`.
