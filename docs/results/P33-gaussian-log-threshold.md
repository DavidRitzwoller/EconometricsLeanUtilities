# P33 · Gaussian tails at a logarithmic threshold

[Large and moderate deviations](topics/deviations.md) · [`higher_power_exp_bound`](../../ELU/Asymptotics/Rates/GaussianLogThreshold.lean)

Suppose $X$ is centered Gaussian with variance at most $Cw^2$, where $C,w>0$. For $0<v≤1$ and $q>0$ the probability that $|X|≥√{2Cq}w√{log(1/v)}$ is at most $2v^q$.

[GaussianLogThreshold](../../ELU/Asymptotics/Rates/GaussianLogThreshold.lean) substitutes the level into [P30](P30-gaussian-norm-tail.md). For $v$ positive tending to zero, $exp(-c/v)+Bv^{q+1}$ is negligible relative to $v^q$ for $c>0$. This follows from [Mathlib's power times exponential limit](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean#L141-L145) at the reciprocal argument.

The [example](../../examples/GaussianLogThreshold.lean) uses a standard normal and a cubic bound, then absorbs cubic and reciprocal exponential errors at the quadratic rate. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/GaussianLogThreshold.lean`.
