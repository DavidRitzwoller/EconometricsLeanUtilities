# P81 · Exponential vectors and Laplace uniqueness

[Gaussian chaos and covariance contractions](topics/chaos.md) · [`wickVector_total`](../../ELU/Probability/Gaussian/Chaos/WickExponential.lean)

## Statement and proof

[**LaplaceUniqueness**](../../ELU/Probability/Gaussian/Chaos/LaplaceUniqueness.lean) proves uniqueness for finite measures on a separable real Banach space with finite Laplace transform on the dual. Restrict to each line and apply [Mathlib's complex transform identity](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Moments/ComplexMGF.lean) at the imaginary unit. Equality follows from [uniqueness for characteristic functions](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Measure/CharacteristicFunction/Basic.lean). For a real square-integrable density $g$ use the two nonnegative densities $|g|$ and $|g|+g$.

[**ExponentialTotal**](../../ELU/Probability/Gaussian/Chaos/ExponentialTotal.lean) applies the signed result to the orthogonal complement of the real exponentials, allowing a nonzero normalization. [**WickExponential**](../../ELU/Probability/Gaussian/Chaos/WickExponential.lean) uses the scalar normal transform of each linear projection. For the standard product law, $W_t(x)=\exp(t^\top x-t^\top t/2)$ has mean one, and $\langle W_s,W_t\rangle=\exp(s^\top t)$. The vectors form a total family in real $L^2$.

[**GramIsometry**](../../ELU/Probability/Gaussian/Chaos/GramIsometry.lean) extends a Gram-preserving assignment on any total family. Use finite linear combinations and [Mathlib's isometric extension](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Normed/Operator/Extend.lean). The example tests totality in arbitrary finite dimension.

## Checks

See the [example](../../examples/WickExponential.lean). Run `python3 scripts/check.py dev examples/WickExponential.lean`. Native proof. Development API. Independent review pending.
