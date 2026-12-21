# P150 · Change of two threshold indicators with one row in common

## Statement

[sharedGramCov_change](../../ELU/Probability/SharedCovariance.lean) gives a uniform coefficient multiplying the mixed change of the shared entry, for four nearby Gaussian covariances with the prescribed marginal equalities. [sharedGram_transfer](../../ELU/Probability/SharedGramTransfer.lean) applies to the four choices of a matrix P or the identity acting separately on each pair of rows. If q bounds the distance to the duplicated reference and r bounds the three covariances involving the removed rows, the error is at most 96 (F + K) (q r + r²), where F r bounds the absolute change covariance. K depends only on the weight bounds, column count and threshold. The coefficient is common to all row choices, P, q, r and F.

## Proof blueprint

[Complement both events](../../ELU/Probability/GramSquareEvent.lean), using the [measure of the union and intersection](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Measure/Real.lean#L259), and rescale the strict threshold by the square root of the number of columns. A nonpositive threshold is automatic. In the mixed difference of covariances the [product of the marginal changes](../../ELU/Probability/SharedMargins.lean) has a quadratic bound by the [variance comparison](../../ELU/Probability/GaussianGramPerturbation.lean). Use the [signed joint probability comparison](P149-shared-cosine.md) for the other term.

For the [four endpoints](../../ELU/Probability/GramEndpoint.lean) first transform rows and then diagonalize the column covariance. This preserves the coupling within the two pairs and allows the row covariance to be singular by [positive semidefinite congruence](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/LinearAlgebra/Matrix/PosDef.lean#L365). Compute their mixed difference exactly. [Removal bounds](../../ELU/Probability/GramEndpointBound.lean) control every entry. Outside the local neighborhood use the crossing bound directly. Internal derivation. The example uses the same array for the original and transformed observations.

## Checks

See the [example](../../examples/SharedGramTransfer.lean). Run `python3 scripts/check.py dev examples/SharedGramTransfer.lean`. Native proof. Development API. Independent review pending.
