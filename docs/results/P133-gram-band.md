# P133 · Gaussian inner products near a threshold

[Gaussian vectors and arrays](topics/arrays.md) · [`GaussianArray.gram_band`](../../ELU/Probability/Gaussian/GramMatrices/Tails/GramBand.lean)

## Statement

[GaussianArray.gram_band](../../ELU/Probability/Gaussian/GramMatrices/Tails/GramBand.lean) bounds the probability that an absolute inner product lies within w of a fixed threshold. The two row variances are one, the residual row variance and column eigenvalues are bounded below by a positive c and the column eigenvalues are bounded above by C. For positive α and a standardized width bound q as specified in the theorem, the bound is twice the smaller of q and α times the actual exceedance probability plus (1 + 1/α)q², with an additional exponential lower tail for the row length.

## Proof blueprint

- Compare the density averages of adjacent intervals by the [mean value theorem](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Calculus/Deriv/MeanValue.lean). The standard Gaussian density has derivative bounded by one. This yields [the relative interval inequality](../../ELU/Probability/Gaussian/GramMatrices/Tails/GaussianRelativeInterval.lean).
- [Standardize and reflect](../../ELU/Probability/Gaussian/Concentration/GaussianBand.lean) to cover both boundaries including equality. [Integrate the section comparisons](../../ELU/Probability/Gaussian/GramMatrices/Tails/SectionComparison.lean) for a [random linear form](../../ELU/Probability/Gaussian/Concentration/ConditionalGaussianBand.lean), allowing a bad set for its coefficients.
- Regress the second row on the first and use the lower variance bound whenever the squared norm of the first row is at least half its expectation. Apply [the Gaussian norm bound](../../ELU/Probability/Gaussian/Concentration/GaussianNormTail.lean) to the exceptional set.

All arguments are internal. The example isolates the non-Gaussian random coefficient case.

## Checks

See the [example](../../examples/GramBand.lean). Run `python3 scripts/check.py dev examples/GramBand.lean`. Native proof. Development API. Independent review pending.
