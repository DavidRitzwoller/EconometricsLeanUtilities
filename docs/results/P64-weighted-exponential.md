# P64 · Exponential remainders from weighted moment growth

[Probability and moment inequalities](topics/inequalities.md) · [`weighted_exponential_remainder`](../../ELU/Analysis/Series/WeightedExponential.lean)

## Statement and proof

Let $W,R\ge0$ have all finite moments and suppose $E[WR^m]\le B(Km)^m$ for all integers $m\ge0$, including $EW\le B$. For $t\ge0$ with $4eKt\le1/2$,

$$E[W(v^2+R^2)e^{tR}]\le2B(v^2+4e^2K^2).$$

1. [MomentSeries](../../ELU/Analysis/Series/MomentSeries.lean) uses the [bound for a single term of the exponential series](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Complex/Exponential.lean#L286) and $(m+2)^2\le4\cdot4^m$. Both the ordinary and shifted moment series have a geometric majorant.
2. [NonnegativeSeries](../../ELU/Analysis/Series/NonnegativeSeries.lean) establishes integrability by nonnegative termwise integration and uses [summability of the integrated norms](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/DominatedConvergence.lean#L115) to bound the integral.
3. [WeightedExponential](../../ELU/Analysis/Series/WeightedExponential.lean) expands the [exponential](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Normed/Algebra/Exponential.lean#L643) and combines the terms of orders $m$ and $m+2$.
4. [WeightedLocalBound](../../ELU/Analysis/Series/WeightedLocalBound.lean) handles an affine bound $a+bR$ outside $R\le c$ by charging $(a/c+b)R^3/c^2$ to the third weighted moment.

The example takes $W=R$ bounded between zero and one.

## Checks

See the [example](../../examples/WeightedExponential.lean). Run `python3 scripts/check.py dev examples/WeightedExponential.lean`. Native proof. Development API. Independent review pending.
