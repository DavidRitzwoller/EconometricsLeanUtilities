# P143 · Linear and quadratic bounds for Gram selection changes

## Statement

[GaussianArray.gram_selection_linear](../../ELU/Probability/GramSelectionBound.lean) bounds the probability of an off-diagonal selection change by a multiple of the local covariance bound. It applies at every threshold. The positive lower scale must bound the two exponential error probabilities above and be no larger than the local bound. The multiplier depends on the column dimension, spectral bounds, lower scale and tail level.

[GaussianArray.gram_selection_quadratic](../../ELU/Probability/GramSelectionBound.lean) applies to a diagonal entry at a raw threshold at most a quarter of the trace of the column covariance. The exponential remainder may be as large as the square of the local bound.

## Proof blueprint

For a diagonal entry, [scale to unit variance](../../ELU/Probability/GramDiagonalTail.lean) by a diagonal row map and apply the [lower tail of a Gaussian norm](../../ELU/Probability/GaussianNormTail.lean) to both endpoints. The [row removal inequality](../../ELU/Probability/RemovedCovariance.lean) keeps both variances above one half for small local bounds.

For a distinct pair use the [coupled Gram bound](../../ELU/Probability/ProjectedGramTail.lean). [Scale the band width](../../ELU/Probability/GramWidthBound.lean) by the square root of a lower trace bound, and use the lower scale to majorize the square root of the local bound by a linear function. Large changes use the probability bound of one. The [square root identities](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Real/Sqrt.lean#L153) include zero.

Internal derivation. The example applies the diagonal bound to the covariance of two indicator changes.

## Checks

See the [example](../../examples/GramSelectionBound.lean). Run `python3 scripts/check.py dev examples/GramSelectionBound.lean`. Native proof. Development API. Independent review pending.
