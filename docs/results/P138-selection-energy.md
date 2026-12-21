# P138 · Lower bound for the variance after centering a selection matrix

## Statement

[SelectionMatrix.energy_tail](../../ELU/Probability/SelectionEnergy.lean) treats a symmetric matrix of event indicators. Off a graph of degree at most s, each inclusion probability is p. Selections on pairs with no connecting graph edge are uncorrelated. On triples with no graph edge, joint inclusions at a common vertex have probability at most εp/64 + Kr.

If (s+1)/n ≤ 2r and 0 < ε ≤ 1, then with probability at least 1−ε either p ≤ (512+64K)r/ε or twice the variance of the selected, centered Gaussian quadratic form is at least c²n²p. Here c is the lower bound on the original covariance. The coefficient in the latter bound is independent of ε.

## Proof blueprint

[Count](../../ELU/Probability/SelectionCount.lean) both orders of each pair. Sum absolute covariances by the neighbors of each fixed pair. Expand the [squared row totals](../../ELU/Probability/SelectionRows.lean) over triples, charging the exceptional triples to their three possible edges. Apply [Chebyshev](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Variance.lean#L422) and [Markov](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L1185) in [SelectionTails](../../ELU/Probability/SelectionTails.lean). [Double centering](../../ELU/Probability/CenteredFrobenius.lean) loses at most twice the sum of squared row counts divided by n. Use the lower spectral bound before projection.

The derivation is internal. The example specializes to identity covariance and a graph without off-diagonal edges.

## Checks

See the [example](../../examples/SelectionEnergy.lean). Run `python3 scripts/check.py dev examples/SelectionEnergy.lean`. Native proof. Development API. Independent review pending.
