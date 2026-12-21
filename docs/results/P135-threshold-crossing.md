# P135 · Disagreement between two threshold rules

[Estimation and selection](topics/selection.md) · [`relative_threshold_crossing`](../../ELU/Statistics/Selection/ThresholdCrossing.lean)

## Statement

Under a finite measure, the disagreement between $\{|X|\ge\delta\}$ and $\{|Y|\ge a\}$ is covered by the band $\{||X|-\delta|\le w\}$ and the exceptional set $\{|Y-X|+|a-\delta|>w\}$. For two perturbed rules, a relative band bound with $0\le\alpha\le1/4$ gives the minimum of an absolute bound and a bound involving the second rule's exceedance probability.

## Proof blueprint

[ThresholdCrossing](../../ELU/Statistics/Selection/ThresholdCrossing.lean) first uses the reverse triangle inequality for the two absolute values. Compare each perturbed rule to the reference rule and combine the two symmetric differences. In the relative term replace the reference probability by the second exceedance probability plus its disagreement cost.

## Mathlib inputs

[triangle inequality for the measure of a symmetric difference](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Measure/Real.lean#L277-L285)

## Example and review

The [example](../../examples/ThresholdCrossing.lean) compares a rounded normal observation with the original at a common threshold. Run `python3 scripts/check.py dev examples/ThresholdCrossing.lean`.

Native proof. Development API. Independent review pending.
