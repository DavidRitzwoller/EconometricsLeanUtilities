# P104 · A signed Gaussian matching series

## Statement

[MatchingLaplace](../../ELU/Probability/MatchingLaplace.lean) specifies
the integral of the normalized exponential at z as the average of
exp(txq(Cz)), where q is a perfect matching form on m copies of n
vertices and x has a finite mixing law. Suppose C is a contraction
whose output is centered in each copy. For mixing laws satisfying
[MatchedMoments](../../ELU/Probability/MatchedMoments.lean), n > 1,
L ≥ 1 and |t|√(8m) ≤ 1/2, the difference of integrals of any test f
in L² of both mixtures and white noise has magnitude at most

    (|t|√(mn) / ((n−1)L²) + 2⁻ᴸ) ‖f‖₂,

where the norm uses white noise. The event bound drops the norm.

## Proof blueprint and sources

Native proof. [MatchingChaos](../../ELU/Probability/MatchingChaos.lean)
takes the degree 2j Gaussian coefficient and applies the tensor power
of C. The first matching term is the diagonal trace, with all higher
terms given by the [uniform matching coefficients](P101-matching-coefficients.md).
Pinned Mathlib gives the [coordinate norm estimate](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Normed/Lp/lpSpace.lean#L692).
Apply [P102](P102-matched-series.md) to the signed series.
The positive value of the transform at twice each test vector
ensures square integrability. Apply [P103](P103-wick-series.md)
to pass to arbitrary tests. The transform identity and contraction are
explicit inputs.

## Checks

See the [example](../../examples/MatchingLaplace.lean). Run `python3 scripts/check.py dev examples/MatchingLaplace.lean`. Native proof. Development API. Independent review pending.
