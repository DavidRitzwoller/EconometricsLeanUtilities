# P115 · Logarithmic integer orders

[Convergence and stochastic order](topics/convergence.md) · [`tendsto_logOrder_pow_div`](../../ELU/Asymptotics/Rates/LogarithmicOrder.lean)

## Statement and proof blueprint

[LogarithmicOrder](../../ELU/Asymptotics/Rates/LogarithmicOrder.lean) sets
L = ⌈C log(2+s)⌉ for a positive real coefficient. For s ≥ 2 and
log s ≥ 1, L ≤ (2C+1) log s by 2+s ≤ s² and rounding up.
Consequently Lᵏ/s tends to zero for every fixed natural k. For
C > 2/log 2 the lower rounding bound yields s² ≤ 2ᴸ directly by
taking logarithms. Thus s 2⁻ᴸ ≤ 1/s for positive s.

## Sources

Native proof. The limit uses [isLittleO_log_rpow_rpow_atTop](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean#L363)
with exponents k and 1. The logarithm comparison uses
[Real.log_pow](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean).

## Checks

See the [example](../../examples/LogarithmicOrder.lean). Run `python3 scripts/check.py dev examples/LogarithmicOrder.lean`. Native proof. Development API. Independent review pending.
