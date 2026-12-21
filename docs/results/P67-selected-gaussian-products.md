# P67 · Covariance of screened Gaussian products

[Conditioning and independent inputs](topics/conditional.md) · [`GaussianVector.selected_product_covariance`](../../ELU/Probability/Conditional/SelectedGaussianProducts.lean)

## Statement and proof

For a centered finite Gaussian vector $X$ with covariance $A$, let $S,T$ be events in a second random element independent of $X$. [SelectedGaussianProducts](../../ELU/Probability/Conditional/SelectedGaussianProducts.lean) gives the covariance of $X_iX_j1_S$ and $X_kX_l1_T$ as

$$
 (A_{ik}A_{jl}+A_{il}A_{jk})P(S\cap T)
   + A_{ij}A_{kl}\bigl(P(S\cap T)-P(S)P(T)\bigr).
$$

1. [EventCovariance](../../ELU/Probability/Conditional/EventCovariance.lean) factors both means and the joint product integral by [independent selection](../../ELU/Probability/Conditional/IndependentSelection.lean). It identifies the probability difference with the covariance of indicators using [the centered product formula](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Covariance.lean#L56). Its absolute value is at most the first probability.
2. [Wick's fourth moment](../../ELU/Probability/Gaussian/Moments/GaussianMoments.lean) gives three contributions. The within-pair term combines with the product of the two selected means. The two remaining terms multiply the joint probability. The formula includes coincident indices.
3. For separable Gaussian arrays, [GaussianBlocks](../../ELU/Probability/Gaussian/Arrays/GaussianBlocks.lean) projects onto two row blocks. Zero cross entries give [independence of Gaussian blocks](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Distributions/Gaussian/HasGaussianLaw/Independence.lean#L337). Composition gives independence of the two inner products.
4. [PairVariance](../../ELU/Probability/Conditional/PairVariance.lean) uses [variance of a sum](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/Variance.lean#L315) on a product index and divides by the fourth power of the number of indices. No independence enters this step.

The examples give variance $3p-p^2$ for an independently selected standard Gaussian square, independence of row energies for the identity row factor, and the variance of an average when all entries are identical.

## Related calculation

For measurable events in a probability space, `eventCov_compl_compl` in [EventCovariance](../../ELU/Probability/Conditional/EventCovariance.lean) shows that complementing both indicators preserves their covariance. Expand the complement of the union and use the two-event addition formula.

## Checks

See the [example](../../examples/SelectedGaussianProducts.lean). Run `python3 scripts/check.py dev examples/SelectedGaussianProducts.lean`. Native proof. Development API. Independent review pending.
