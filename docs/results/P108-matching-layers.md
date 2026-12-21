# P108 · Gaussian comparison across matching layers

## Statement and proof blueprint

A sum of s independent uniform matching perturbations of size θ ≥ 0
has the identity as baseline and independent weights in [0,1].
For mixtures with matched higher moments, every event discrepancy
is at most s times the [one-layer cost](P106-matching-experiment.md)
at θ/b for 0 < b ≤ 1−sθ, under the one-layer size bounds. The same bound holds with a
common positive semidefinite covariance added to every component.

[LayerCovariance](../../ELU/Algebra/LayerCovariance.lean) controls
each quadratic form of a sum of Hermitian contractions, with no
restriction on overlapping layers. Zero the selected weight to
isolate the common background. [MatchingLayers](../../ELU/Probability/MatchingLayers.lean)
applies the single-layer comparison for every fixed choice of the
remaining draws. Use [P107](P107-layer-telescoping.md) to sum.

## Sources

Native proof. Pinned Mathlib provides
[matrix-vector multiplication of a sum](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Matrix/Basic.lean#L1217),
[dot products of sums](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Data/Matrix/Mul.lean#L168) and
[conjugate transpose of sums](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/LinearAlgebra/Matrix/ConjTranspose.lean#L395).

## Checks

See the [example](../../examples/MatchingLayers.lean). Run `python3 scripts/check.py dev examples/MatchingLayers.lean`. Native proof. Development API. Independent review pending.
