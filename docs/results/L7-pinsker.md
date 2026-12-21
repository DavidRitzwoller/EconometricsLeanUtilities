# L7 · Pinsker for exponential densities

[Statistical decision theory](topics/decision.md) · [`pinsker_exponential`](../../ELU/Literature/Pinsker/Theorem.lean)

## Source and scope

Alexandre B. Tsybakov (2009), [Introduction to Nonparametric Estimation](https://doi.org/10.1007/978-0-387-79052-7), p. 88, Lemma 2.5(i), the first Pinsker inequality. This is the reference for the statement. The proof below uses exponential tests.

## Statement correspondence

The [statement](../../ELU/Literature/Pinsker/Statement.lean) is `ELU.ExponentialPinsker Ω`. The [endpoint](../../ELU/Literature/Pinsker/Theorem.lean) is `ELU.pinsker_exponential (Ω : Type*) [MeasurableSpace Ω] : ExponentialPinsker Ω`. For any two probabilities $\mu,\nu$ with $d\nu=\exp(L)d\mu$, $L$ measurable and $\nu$-integrable, every measurable $A$ satisfies
$$
|\nu(A)-\mu(A)| \le \sqrt{E_\nu L/2}.
$$
Total variation here is the supremum of these absolute differences. The specialization uses a strictly positive density with finite log moment. It covers the direction of divergence needed for [L8](L8-gaussian-tv.md).

## Proof blueprint

1. Center the event indicator under $\mu$. [Hoeffding's lemma](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/SubGaussian.lean#L859) gives parameter $1/4$.
2. Use [P72](P72-entropy-test.md) with $t=4(\nu(A)-\mu(A))$, which allows either sign.
3. Rearrange the squared inequality and take the square root.

## Verification and review

Source and specialization compared by Codex. The [example](../../examples/Pinsker.lean) checks the advertised signature and compares a centered normal of variance two to one of unit variance. Run `python3 scripts/check.py dev examples/Pinsker.lean`. Independent review pending. Development API.
