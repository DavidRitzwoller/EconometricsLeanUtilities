# P80 · Marginals of weighted Gaussian Gram events

[Gaussian vectors and arrays](topics/arrays.md) · [`abs_weightedGramCov_le_tail`](../../ELU/Probability/Gaussian/GramMatrices/GramBlockMarginals.lean)

## Statement

For a Gaussian array with independent columns and positive semidefinite row covariance, a weighted Gram event has a two-row marginal law. Its indicator covariance with a second Gram event is bounded in absolute value by its own probability. The two orderings of each pair give the same event.

## Proof blueprint

[GramBlockMarginals](../../ELU/Probability/Gaussian/GramMatrices/GramBlockMarginals.lean) restricts the covariance matrix to the selected rows and applies the weighted Gram law. Exchange the rows inside the finite sum and use symmetry of event covariance. The marginal bound then follows from the inequality for two arbitrary events.

## Example and review

The [example](../../examples/GramBlockMarginals.lean) uses one column and two uncorrelated rows. Run `python3 scripts/check.py dev examples/GramBlockMarginals.lean`.

Native proof. Development API. Independent review pending.
