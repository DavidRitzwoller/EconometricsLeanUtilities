# P75 · Conditional pair variance

[Conditioning and independent inputs](topics/conditional.md) · [`conditional_event_covariance`](../../ELU/Probability/Conditional/ConditionalEventCovariance.lean)

## Statement and proof

Consider a square-integrable array indexed by ordered pairs, on a probability space with a sub-$\sigma$-algebra. The mean conditional variance of its pair average is the sum of the pairwise covariance differences divided by the fourth power of the index cardinality. Each difference subtracts the covariance of the two conditional means.

1. [ConditionalPairVariance](../../ELU/Probability/Conditional/ConditionalPairVariance.lean) applies [total variance](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/CondVar.lean#L141) and the averaging identities in [P69](P69-pair-average.md). Use the [covariance identity](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Covariance.lean#L56) and integrate the conditional expectations to represent each difference as the mean of a conditional covariance.
2. [ConditionalEventCovariance](../../ELU/Probability/Conditional/ConditionalEventCovariance.lean) treats selections from two independent inputs $X,Y$. Conditional on $X$, weights $f(X)$ and $g(X)$ multiply the covariance of the sections of the two events in $Y$. Apply [P54](P54-weighted-selection.md) to both selections and their product. The events may depend on both inputs, including through a common random threshold.

The examples check the Bernoulli variance for the same event twice and the zero contribution from known summands.

## Checks

See the [example](../../examples/ConditionalPairVariance.lean). Run `python3 scripts/check.py dev examples/ConditionalPairVariance.lean`. Native proof. Development API. Independent review pending.
