# P111 · Full-data distance for matching priors

## Statement

With s layers and m independent Gaussian columns, let the row
covariance be I plus θ times a nonnegative weighted sum of matching
matrices. Each column has an independent common mean with variance
m²/n. Set 0 < b ≤ 1−sθ and t = θ/b, with θ ≥ 0, n > 1,
|t| ≤ 1 and |t|√(8m) ≤ 1/2. Under [matched weight moments](P99-matched-moments.md),
averaged probabilities of any measurable event differ by at most

    s (|t|√(mn) / ((n−1)L²) + 2⁻ᴸ) + 2√(1/m³).

## Proof blueprint and sources

1. [MatchingRowSum](../../ELU/Probability/MatchingRowSum.lean)
   proves entrywise nonnegativity, unit diagonal, at most s
   off-diagonal neighbors and common row sum 1 + θ ∑ⱼ wⱼ.
2. [MatchingMask](../../ELU/Probability/MatchingMask.lean)
   subtracts the common eigenvalue along constants. Integrating the
   mean adds m² there. Apply [P110](P110-constant-noise.md) to replace
   that conditional variance by m².
3. [LabelPrior](../../ELU/Probability/LabelPrior.lean)
   separates draw, label and mean integrals by
   [Fubini](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Prod.lean#L444).
   [MatchingPrior](../../ELU/Probability/MatchingPrior.lean)
   verifies measurability and averages the replacement bound.
4. [MatchingDistance](../../ELU/Probability/MatchingDistance.lean)
   uses the common covariance (m²−1)P along constants in
   [P108](P108-matching-layers.md), then pays for both replacements.

Native argument. The prior is a probability on parameters. Its
conditional observation law has the given means and covariance.

## Checks

See the [example](../../examples/MatchingDistance.lean). Run `python3 scripts/check.py dev examples/MatchingDistance.lean`. Native proof. Development API. Independent review pending.
