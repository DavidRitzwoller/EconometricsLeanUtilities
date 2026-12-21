# P154 · Comparing covariances of Gaussian functionals

[Gaussian comparison and perturbations](topics/comparison.md) · [`StandardCoupling.functional_change`](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/FunctionalTransfer.lean)

## Statement

Consider two standard Gaussian couplings with cross matrices $S,T$, possibly on different probability spaces. The same two functions have second-moment norm bounds $a,b$, and at least one function is even. If $S,T$ have operator norm at most both $r<1$ and $p$, and $\|S-T\|\le e$, the absolute change of covariance is at most $2peab/(1-r)$. The bounds are nonnegative.

## Proof blueprint

[FunctionalTransfer](../../ELU/Probability/Gaussian/Perturbation/PairedArrays/FunctionalTransfer.lean) expresses each covariance as an inner product of centered Gaussian transforms with a tensor transfer operator. The constant and odd terms of the centered even factor vanish. Bound the remaining operator difference and transpose the coupling when the even factor is on the left.

## Mathlib inputs

[Mathlib L² inner product](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Function/L2Space.lean#L139)

## Example and review

The [example](../../examples/FunctionalTransfer.lean) uses unit moment bounds and cross norms at most one half to obtain a bound of twice the norm change. Run `python3 scripts/check.py dev examples/FunctionalTransfer.lean`.

Native proof. Development API. Independent review pending.
