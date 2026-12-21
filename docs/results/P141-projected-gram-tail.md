# P141 · Selection changes after row transformations

[Gaussian vectors and arrays](topics/arrays.md) · [`GaussianArray.gram_change_selection`](../../ELU/Probability/Gaussian/GramMatrices/Tails/ProjectedGramTail.lean)

## Statement

[GaussianArray.gram_change_selection](../../ELU/Probability/Gaussian/GramMatrices/Tails/ProjectedGramTail.lean) bounds the probability that the absolute value of an inner product crosses a threshold after a common linear transformation of the rows. The bound is uniform in the threshold. The original two rows have unit variance and correlation bounded away from the endpoints. The column covariance is positive definite with spectrum in a fixed compact positive interval.

[GramChange](../../ELU/Probability/Gaussian/GramMatrices/Tails/ProjectedGramTail.lean) records the two mixed covariances and the relevant variances. The width is for a sum over all columns. [GaussianArray.gram_entry_tail](../../ELU/Probability/Gaussian/GramMatrices/Tails/GramEntryTail.lean) controls an average.

## Proof blueprint

Apply the [integral Markov inequality](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L1185) to the [shifted exponential](../../ELU/Probability/Gaussian/Concentration/QuadraticLevelTail.lean). Use the product cumulant bound with [rescaled weights](../../ELU/Probability/Gaussian/Concentration/WeightedProductTail.lean) and rotate the columns to their eigenbasis. Stack the original and transformed row maps to [control mixed products](../../ELU/Probability/Gaussian/GramMatrices/Tails/CrossGramTail.lean). Subtract the two inner products one factor at a time and apply the [Gaussian band bound](../../ELU/Probability/Gaussian/GramMatrices/Tails/GramBand.lean).

Internal derivation. The example combines the two inequalities to control the transformed average with the original covariance and an explicit allowance for the change.

## Checks

See the [example](../../examples/ProjectedGramTail.lean). Run `python3 scripts/check.py dev examples/ProjectedGramTail.lean`. Native proof. Development API. Independent review pending.
