# P72 · Entropy bounds for exponential tests

[Statistical decision theory](topics/decision.md) · [`subgaussian_entropy_test`](../../ELU/Probability/Distributions/EntropyTest.lean)

## Statement and proof

Let $\nu$ be a probability law with density $\exp L$ relative to a measure $\mu$. Suppose $L$ and $X$ are integrable under $\nu$, and $\exp X$ is integrable under $\mu$ with integral at most $\exp a$. Then $E_\nu X\le E_\nu L+a$.

1. [EntropyTest](../../ELU/Probability/Distributions/EntropyTest.lean) cancels the positive density inside the $\nu$-integral of $\exp(X-L)$, verifying integrability in the same step.
2. Apply [the tangent inequality for the exponential](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Complex/Exponential.lean#L661) to $X-L-a$ under $\nu$ and integrate.
3. For a sub-Gaussian test with parameter $c$ under $\mu$, apply this result to $tX$ for any real $t$ with $a=ct^2/2$. The [example](../../examples/EntropyTest.lean) specializes to a unit shift and unit parameter. [L7](L7-pinsker.md) uses centered event indicators.

## Checks

See the [example](../../examples/EntropyTest.lean). Run `python3 scripts/check.py dev examples/EntropyTest.lean`. Native proof. Development API. Independent review pending.
