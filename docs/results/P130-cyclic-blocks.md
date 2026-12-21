# P130 · Averaging mean and variance errors over cyclic blocks

## Statement and proof blueprint

[BlockComparison](../../ELU/Probability/BlockComparison.lean)
adds the squared deviation of the sample mean from t to the
positive part of v/8 minus the sample variance. A change of
observations costs their mean squared difference. The reference
mean may change by a squared error, and the two reference variances
need only obey v ≤ 2w + 2e.

[CyclicBlocks](../../ELU/Probability/CyclicBlocks.lean)
averages every translate of the first m indices under modular addition.
Translations permute the full sample. The squared error of the mean
cannot increase on averaging, and fitting a separate mean in each
block can only reduce its residual sum of squares.
[BlockAveraging](../../ELU/Probability/BlockAveraging.lean)
integrates this inequality for a random vector and random reference
values. No independence among the blocks is used.

## Sources

Native proof using [the residual sum identity](../../ELU/Analysis/WeightedRMS.lean#L61)
and [P129](P129-quadratic-block.md).

## Checks

See the [example](../../examples/CyclicBlocks.lean). Run `python3 scripts/check.py dev examples/CyclicBlocks.lean`. Native proof. Development API. Independent review pending.
