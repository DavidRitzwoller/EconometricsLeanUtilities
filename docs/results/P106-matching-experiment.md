# P106 · Gaussian matching experiment

## Statement

Let a uniform perfect matching on n vertices have adjacency M and
let P be orthogonal projection onto constants. Given M and an
independent finite weight x, observe m independent centered Gaussian
vectors with covariance B + θx(M−P). Assume B ≥ bI for b > 0.
For any two weight laws in [P99](P99-matched-moments.md), put
t = θ/b. If n > 1, L ≥ 1, |t| ≤ 1 and |t|√(8m) ≤ 1/2, the difference
of probabilities of any measurable event has magnitude at most
|t|√(mn)/((n−1)L²) + 2⁻ᴸ.

## Proof blueprint and sources

1. [ArrayCopies](../../ELU/Probability/ArrayCopies.lean) lifts the
   centering contraction to m copies. [ResidualMatch](../../ELU/Probability/ResidualMatch.lean)
   proves that the quadratic form of M−P is the matching form on
   centered inputs, counted twice. Use the quadratic bound to show
   I + tx(M−P) is positive semidefinite.
2. [FlatArrayLaw](../../ELU/Probability/FlatArrayLaw.lean) and
   [MatchingExperiment](../../ELU/Probability/MatchingExperiment.lean)
   compute the normalized Laplace transform in product coordinates
   using [GaussianVector.laplace](../../ELU/Probability/WickExponential.lean#L33).
   Apply [P104](P104-matching-laplace.md).
3. [MatchingBackground](../../ELU/Probability/MatchingBackground.lean)
   adds common independent noise of covariance B−bI using
   [Gaussian convolution](../../ELU/Probability/NoiseMoments.lean#L32)
   and [P105](P105-finite-mixture.md).

Native proof. Pinned Mathlib supplies
[Hermitian scaling](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/LinearAlgebra/Matrix/Hermitian.lean#L262).
The ambient representation retains independent noise on the constant
direction for the identity background.

## Checks

See the [example](../../examples/MatchingExperiment.lean). Run `python3 scripts/check.py dev examples/MatchingExperiment.lean`. Native proof. Development API. Independent review pending.
