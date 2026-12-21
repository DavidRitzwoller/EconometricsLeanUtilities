# P135 · Crossings under two block regressions

## Statement

[GaussianArray.residual_selection_comparison](../../ELU/Probability/ResidualSelection.lean) bounds the probability of different decisions for any two regressor blocks. The normalized thresholds may differ through the number of remaining columns. The theorem states both the uniform and the relative bound with explicit width and tail parameters. It assumes unit diagonal entries and positive conditioning bounds, a cutoff between zero and one quarter, and a log-tail parameter at least one. The two row indices may coincide.

## Proof blueprint

1. [ScreenPerturbation](../../ELU/Probability/ScreenPerturbation.lean) accounts for the change in the Gram entry using P134 and for the change in normalization directly.
2. [CommonGramBand](../../ELU/Probability/CommonGramBand.lean) applies P133 off the diagonal. On the diagonal use the lower norm tail, or the probability bound by one if the width is large.
3. [ThresholdCrossing](../../ELU/Probability/ThresholdCrossing.lean) covers the symmetric difference by the band and the perturbation event. Apply the [triangle inequality for the measure of a symmetric difference](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Measure/Real.lean#L277-L285). Absorb the contribution from replacing the common tail by the second tail using α ≤ 1/4.

The comparison does not require independence of the two decisions. This is a native finite-sample proof.

## Checks

See the [example](../../examples/ThresholdCrossing.lean). Run `python3 scripts/check.py dev examples/ThresholdCrossing.lean`. Native proof. Development API. Independent review pending.
