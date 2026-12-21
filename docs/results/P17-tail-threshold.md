# P17 · Simultaneous upper-tail thresholds

[Probability and moment inequalities](topics/inequalities.md) · [`upperTail_threshold_ray`](../../ELU/Probability/Distributions/TailThreshold.lean)

## Statement and proof

Let $X_i$ be a finite collection of measurable real functions on a finite measure space. Suppose that for each index $i$ and each real number $a$, the level set $X_i=a$ has measure zero. For every $q>0$ the set
$$
S=\{t\geq0:\ \mu\{X_i\geq t\}\leq q\ \text{for every }i\}
$$
is nonempty and equals $[\inf S,\infty)$. The result allows dependence, flat intervals in the tails and an empty index set. It places no joint null-set requirement over all levels.

[TailThreshold](../../ELU/Probability/Distributions/TailThreshold.lean) applies [Mathlib's convergence theorem for indicators](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Indicator.lean#L69-L74) at each level and at infinity. Finiteness of the family gives a common feasible threshold. Closedness gives inclusion of the infimum, and monotonicity gives the whole ray.

The [example](../../examples/TailThreshold.lean) uses three dependent translates of one standard-variance Gaussian draw. The focused check is `python3 scripts/check.py dev ELU.Probability.Distributions.TailThreshold examples/TailThreshold.lean`. Native proof by Codex. Independent human review pending.
