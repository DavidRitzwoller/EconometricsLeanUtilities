# P71 · Local exponential comparison in second moment norm

[Probability and moment inequalities](topics/inequalities.md) · [`weighted_exponential_square`](../../ELU/Analysis/Series/WeightedExponentialFourth.lean)

## Statement and proof

Let $R$ be nonnegative, let $X$ be a possibly dependent weight, and suppose $E[X^2 R^q]\le B(Kq)^q$ for every nonnegative integer $q$. Both variables have all finite moments. If $16eK(2t)\le 1/2$ with $t\ge0$, the second moment norm of $X(v^2+R^2)\exp(tR)$ is at most $\sqrt{4B(v^4+256e^4 K^4)}$.

1. [FourthSeries](../../ELU/Analysis/Series/FourthSeries.lean) bounds $(q+4)^4$ by $256\cdot 16^q$ and $(q+4)^q/q!$ by $\exp(q+4)$. This separates a geometric series from the fourth power of $K$.
2. [WeightedExponentialFourth](../../ELU/Analysis/Series/WeightedExponentialFourth.lean) expands the exponential against the fourth powers of the perturbation and the shift. Use [the nonnegative exponential series comparison](../../ELU/Analysis/Series/WeightedExponential.lean) and $(v^2+R^2)^2\le 2(v^4+R^4)$.
3. [WeightedLocalNorm](../../ELU/Analysis/Series/WeightedLocalNorm.lean) passes to the square root after doubling the exponential parameter. If a local envelope is replaced by $a+bR$ outside $R\le c$, multiply the latter by $(R/c)^4$ there. [Minkowski](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Function/LpSeminorm/LpNorm.lean#L175) gives the additional terms $c^{-4}(a\|XR^4\|_2+b\|XR^5\|_2)$, using the eighth and tenth weighted moments.

The example takes zero shift and exhibits the quadratic dependence on the moment scale.

## Checks

See the [example](../../examples/WeightedLocalNorm.lean). Run `python3 scripts/check.py dev examples/WeightedLocalNorm.lean`. Native proof. Development API. Independent review pending.
