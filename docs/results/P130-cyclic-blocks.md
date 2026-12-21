# P130 · Averaging mean and variance errors over cyclic blocks

[Estimation and selection](topics/selection.md) · [`expected_loss_cyclic`](../../ELU/Statistics/Selection/BlockAveraging.lean)

## Statement and proof blueprint

[BlockComparison](../../ELU/Statistics/Selection/BlockComparison.lean)
adds the squared deviation of the sample mean from t to the
positive part of v/8 minus the sample variance. A change of
observations costs their mean squared difference. The reference
mean may change by a squared error, and the two reference variances
need only obey v ≤ 2w + 2e.

[CyclicBlocks](../../ELU/Statistics/Selection/CyclicBlocks.lean)
averages every translate of the first m indices under modular addition.
Translations permute the full sample. The squared error of the mean
cannot increase on averaging, and fitting a separate mean in each
block can only reduce its residual sum of squares.
[BlockAveraging](../../ELU/Statistics/Selection/BlockAveraging.lean)
integrates this inequality for a random vector and random reference
values. No independence among the blocks is used.

## Sources

Native proof using [the residual sum identity](../../ELU/Statistics/Decision/WeightedRMS.lean#L60)
and [P129](P129-quadratic-block.md).

## Checks

See the [example](../../examples/CyclicBlocks.lean). Run `python3 scripts/check.py dev examples/CyclicBlocks.lean`. Native proof. Development API. Independent review pending.
