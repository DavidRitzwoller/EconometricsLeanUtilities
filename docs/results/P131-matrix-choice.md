# P131 · Independent finite selection of quadratic forms

## Statement and proof blueprint

[FiniteChoice](../../ELU/Probability/FiniteChoice.lean)
expands an integral over the finite image of a random input.
[MatrixChoice](../../ELU/Probability/MatrixChoice.lean) applies the
identity to the Gaussian quadratic moments in [P127](P127-gaussian-quadratic.md).
[IndicatorMatrix](../../ELU/Probability/IndicatorMatrix.lean)
checks finite range for binary entries by encoding a Boolean array.

[QuadraticChange](../../ELU/Probability/QuadraticChange.lean)
identifies the integrated squared difference of independently
selected forms with the expected sum of squared trace difference
and conditional difference variance. Here the difference matrix
is independent of the Gaussian input.

[RandomQuadraticBlock](../../ELU/Probability/RandomQuadraticBlock.lean)
integrates [P129](P129-quadratic-block.md) at a random common matrix.
[BlockReplacement](../../ELU/Probability/BlockReplacement.lean)
then applies [P130](P130-cyclic-blocks.md). If each observation
replacement and the reference matrix change cost at most R in
expectation, the expected loss is at most 8R plus 72C/m times
the expected conditional variance of a single common form.
Only the common matrix is assumed independent of the block.

## Sources

Native argument using [the independent selection identity](../../ELU/Probability/IndependentSelection.lean#L29)
and [the fourth moment bound](P128-gaussian-quadratic-fourth.md).

## Checks

See the [example](../../examples/MatrixChoice.lean). Run `python3 scripts/check.py dev examples/MatrixChoice.lean`. Native proof. Development API. Independent review pending.
