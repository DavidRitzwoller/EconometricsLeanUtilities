# P139 · Joint tails of two Gaussian Gram entries sharing a row

[Gaussian vectors and arrays](topics/arrays.md) · [`GaussianArray.shared_gram_tail`](../../ELU/Probability/Gaussian/GramMatrices/Tails/SharedGram.lean)

## Statement

For independent Gaussian rows with standard marginal variances and independent columns, [GaussianArray.shared_gram_tail](../../ELU/Probability/Gaussian/GramMatrices/Tails/SharedGram.lean#L78) bounds joint exceedance of the absolute weighted Gram averages for two pairs with a common row. It costs twice the marginal tail at √2 times the original threshold.

[gaussianGramTail_rate](../../ELU/Probability/Gaussian/GramMatrices/Tails/GaussianGramRate.lean#L29) gives logarithmic rate k²/2 if the threshold divided by the standard deviation and the square root of the speed tends to k > 0. The speed diverges and is little-oh of the dimension. Normalized weights must be bounded by a common constant divided by the square root of dimension. [LogRate.double_le_mul_sqrt](../../ELU/Probability/Gaussian/GramMatrices/Tails/GaussianGramRate.lean#L53) compares two such tails with doubled rate.

## Proof blueprint

Rotate the two unshared rows to their normalized sum and difference. Check each covariance by matrix multiplication. Two absolute tails cover all four signed one-sided events. Use [standard-pair moderate deviations](../../ELU/Asymptotics/ModerateDeviations/GaussianProductModerate.lean#L63) and the [two-sided transfer](../../ELU/Asymptotics/ModerateDeviations/ModerateAbsolute.lean#L31) after scaling the statistic. Finally [compare logarithms](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean#L149) using a fixed slack in the exponents. The example treats three rows and a threshold depending on dimension.

The derivation is internal.

## Checks

See the [example](../../examples/SharedGram.lean). Run `python3 scripts/check.py dev examples/SharedGram.lean`. Native proof. Development API. Independent review pending.
