# P149 · Mixed change of two Gram probabilities with a common row

## Statement

[sharedGramSquare_change](../../ELU/Probability/SharedCosine.lean) compares two changes in a joint probability for weighted Gaussian products. The four covariance matrices lie within entrywise distance r of the covariance of (X,Y,X,Z) for independent standard Gaussians. Each change has size at most e and their mixed difference has zero diagonal. One common coefficient multiplies its (0,2) entry. For d at least 128 and r at most 1/16, the remainder is bounded by a constant depending on the positive weight bounds times (a + 1)² d r e. The coefficient is chosen before r, e and all four endpoints.

## Proof blueprint

Use the [joint quadratic form](P147-gram-pair-taylor.md), [take real parts](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean#L169) and average the two signs of the second frequency to obtain the [cosine transform](../../ELU/Probability/GramPairCosine.lean) and its [expansion](../../ELU/Probability/GramCosineTaylor.lean). The [direction toward the identity](../../ELU/Probability/GramCosineChord.lean) gives a bound for the coefficient and its [measurability by pointwise limits](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Constructions/BorelSpace/Metrizable.lean#L56) even at the singular reference. [Sign changes](../../ELU/Probability/GramSign.lean) in the two unshared rows leave the transform invariant. Their [four choices](../../ELU/Probability/SharedReference.lean) cancel all entries of the mixed difference except the common-row pair. Apply the [open-square comparison](P148-rectangle-comparison.md). Internal derivation.

The example varies the correlation of the shared copies from one to 1 − t, obtaining one coefficient and a quadratic error over the whole interval.

## Checks

See the [example](../../examples/SharedCosine.lean). Run `python3 scripts/check.py dev examples/SharedCosine.lean`. Native proof. Development API. Independent review pending.
