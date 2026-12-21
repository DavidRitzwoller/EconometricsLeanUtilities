# P37 · Envelope bound for finite products

[Finite sums, matrices and inequalities](topics/support.md) · [`norm_prod_sub_prod_le`](../../ELU/Analysis/Inequalities/ProductComparison.lean)

In a normed field let the two factors at each position have norms at most $w_i$, with difference at most $w_i r_i$ in norm for $r_i\ge 0$. The difference of the products has norm at most $(\prod_i w_i)\sum_i r_i$. Zero envelopes are permitted.

[ProductComparison](../../ELU/Analysis/Inequalities/ProductComparison.lean) inserts one factor at a time, splits the product difference into two terms, and uses [monotonicity of finite products of nonnegative terms](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Algebra/Order/BigOperators/GroupWithZero/Finset.lean#L41-L46). The two bounds combine by distributivity. This is the relative-error form of the telescoping estimate in Feller, volume II, [XVI.5 (5.18)](L4-berry-esseen.md).

The [example](../../examples/ProductComparison.lean) treats a signed product with additive errors bounded by a half at each position. Native proof by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/ProductComparison.lean`.
