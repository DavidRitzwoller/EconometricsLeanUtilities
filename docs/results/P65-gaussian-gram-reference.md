# P65 · Comparison on an event of large probability

[Gaussian comparison and perturbations](topics/comparison.md) · [`good_event_comparison`](../../ELU/Probability/Gaussian/GramMatrices/Comparison/GoodEventComparison.lean)

## Statement

On a probability space let $X\ge0$ and $R^2$ be integrable. Suppose $E X\le p$, $E R^2\le r^2$, $0\le b\le p$, $a,k\ge0$ and $r>0$. If $a\le k(X+b)$ whenever $R\le2r$, then $a\le3pk$.

The separate lemma in [GaussianGramDifference](../../ELU/Probability/Gaussian/GramMatrices/Comparison/GaussianGramDifference.lean) compares two Gaussian Gram tails under local changes of scale and covariance. Its error retains the dependence on the two perturbation sizes and the reference probability.

## Proof blueprint

[GoodEventComparison](../../ELU/Probability/Gaussian/GramMatrices/Comparison/GoodEventComparison.lean) adds $a R^2/(4r^2)$ to the pointwise upper bound to cover the exceptional event. Integrate and absorb the resulting $a/4$. The local tail comparison expands both probabilities at the same unit scale and zero covariance using [P61](P61-gaussian-gram-perturbation.md).

## Example and review

The [example](../../examples/GoodEventComparison.lean) uses a second moment to lower-bound the mass below a cutoff. Run `python3 scripts/check.py dev examples/GoodEventComparison.lean`.

Native proof. Development API. Independent review pending.
