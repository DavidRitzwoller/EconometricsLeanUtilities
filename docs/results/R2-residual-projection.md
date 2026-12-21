# R2 · Residual projection with one centered regressor

[Regression and projections](topics/regression.md) · [`centered_loss_min_iff`](../../ELU/Statistics/Regression/ResidualProjection.lean)

[ResidualProjection](../../ELU/Statistics/Regression/ResidualProjection.lean) expresses the residual matrix row by row. Its action subtracts the sample mean and the fitted component. A centered regressor with positive sum of squares is annihilated by each row. One may therefore subtract any multiple of the regressor before applying the projection. If two entries of the regressor outside an index differ, the corresponding projection row is nonzero. Otherwise the two off-diagonal equations from a zero row would force equality of those entries.

The squared-error loss differs from its minimum by the squared slope difference times the centered regressor sum of squares. This follows by expanding the square and using [residual orthogonality](../../ELU/Algebra/Residualization.lean). Thus the minimizer is unique for any nonconstant regressor. The loss identity includes the constant case.

A [three-observation example](../../examples/ResidualProjection.lean) combines a nonzero row with invariance to subtracting an arbitrary multiple of the regressor. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev ELU.Statistics.Regression.ResidualProjection examples/ResidualProjection.lean`.
