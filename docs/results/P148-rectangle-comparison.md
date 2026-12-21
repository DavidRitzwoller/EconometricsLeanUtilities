# P148 · Open-square comparisons by Fourier inversion

[Normal approximation](topics/normal.md) · [`rectangle_comparison`](../../ELU/Analysis/Fourier/RectangleTest.lean)

## Statement

[rectangle_comparison](../../ELU/Analysis/Fourier/RectangleTest.lean) transfers a signed transform approximation to an approximation of a signed probability. The same scalar coefficient works for all contrasts whose transform differs from a multiple of a common function by at most E divided by (1 + s²)(1 + t²). The error costs at most E times a constant times (a + 1)² for the open square of radius a. [rectangleTest_cosinePair](../../ELU/Analysis/Fourier/RectangleTest.lean) supplies the probability interpretation for a positive radius. The example compares different probability spaces.

## Source and proof blueprint

Compare W. Feller, [An Introduction to Probability Theory and Its Applications, vol. II, second edition](https://www.wiley.com/en-ie/an-introduction-to-probability-theory-and-its-applications-volume-2-2nd-edition-p-9780471257097), XV.3, Theorem 3, p. 509, formula (3.5), for univariate inversion under integrability. Here the integrable bound may hold only on a difference. This is an internal two-dimensional argument, proved directly using the [Fejér law](P39-fejer-law.md) and related to [Fourier smoothing](P40-fourier-smoothing.md).

At cutoff T² shrink both endpoints by 1/T [before smoothing](../../ELU/Analysis/Fourier/FejerBox.lean). The resulting test converges to zero at both endpoints. Use the [cosine representation](../../ELU/Analysis/Fourier/FejerCellTransform.lean) and [integrate the frequency bound](../../ELU/Analysis/Fourier/FejerFrequency.lean) separately in the two variables. [Fubini](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Prod.lean#L482) and [dominated convergence](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/DominatedConvergence.lean#L71) give the [open-square limit](../../ELU/Analysis/Fourier/CosineRectangle.lean). Take one [convergent subsequence](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Topology/Sequences.lean#L303) of the tests of the common function before considering any contrasts.

## Checks

See the [example](../../examples/FejerRectangle.lean). Run `python3 scripts/check.py dev examples/FejerRectangle.lean`. Native proof. Development API. Independent review pending.
