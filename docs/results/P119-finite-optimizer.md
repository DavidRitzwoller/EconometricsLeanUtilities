# P119 · Greatest finite optimizers

[Estimation and selection](topics/selection.md) · [`measurable_lastMin`](../../ELU/Statistics/Selection/MeasurableOptimizer.lean)

## Statement and proof blueprint

[FiniteOptimizer](../../ELU/Statistics/Selection/FiniteOptimizer.lean) defines
`lastMax` and `lastMin` for real scores on any nonempty finite linear
order. The maximizing index wins all comparisons weakly and all
comparisons against larger indices strictly. The converse gives a
characterization of each fiber. Negating scores proves the minimum
version. [MeasurableOptimizer](../../ELU/Statistics/Selection/MeasurableOptimizer.lean)
writes the fibers as intersections of measurable sets when each
score is measurable.

## Sources

Native proof using [Finset.exists_max_image](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Finset/Max.lean#L389)
and [measurable_to_countable'](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean#L45).

## Checks

See the [example](../../examples/FiniteOptimizer.lean). Run `python3 scripts/check.py dev examples/FiniteOptimizer.lean`. Native proof. Development API. Independent review pending.
