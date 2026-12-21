# P121 · Two-sided Gaussian power with increasing variance

[Estimation and selection](topics/selection.md) · [`gaussianReal_power_mono`](../../ELU/Statistics/Selection/GaussianPower.lean)

## Statement and proof blueprint

[GaussianPower](../../ELU/Statistics/Selection/GaussianPower.lean) proves
monotonicity on x ≥ 0 of the probability of |Z| ≥ δ when Z is
Gaussian with mean x and variance v(1+x²) for fixed v > 0. Negating
the signal preserves the probability. A nonpositive threshold gives
probability one.

For positive δ, standardize the closed tails. The standardized
signal x/√(v(1+x²)) increases and the standardized threshold decreases.
At fixed threshold t ≥ 0, differentiation in the standardized signal
gives φ(t−x)−φ(−t−x), which is nonnegative for x ≥ 0.

## Sources

Native proof using the [normal distribution function derivative](../../ELU/Probability/GaussianTaylor.lean#L27)
and [standardization](../../ELU/Probability/Distributions/CdfStandardization.lean#L39).
The calculus step is [monotonicity from derivative sign](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Calculus/Deriv/MeanValue.lean#L425).

## Checks

See the [example](../../examples/GaussianPower.lean). Run `python3 scripts/check.py dev examples/GaussianPower.lean`. Native proof. Development API. Independent review pending.
