# P170 · Ratios of product scales and changes of probability space

[Convergence and stochastic order](topics/convergence.md) · [`tendsto_sqrt_product_ratio`](../../ELU/Asymptotics/Rates/ProductScale.lean)

## Statement

Suppose $a,u,v$ are eventually positive and $x/u\to1$, $y/v\to1$ and $z/\sqrt{auv}\to1$ along a filter. Then $\sqrt{axy}/z\to1$. Separately, a family of measure-preserving maps transfers convergence in the probability filter to a new realization of a measurable statistic.

## Proof blueprint

[ProductScale](../../ELU/Asymptotics/Rates/ProductScale.lean) multiplies the two ratios, takes a square root and divides by the convergent reference ratio. [ProbabilityPullback](../../ELU/Asymptotics/StochasticOrder/ProbabilityPullback.lean) uses equality of event probabilities under the maps.

## Mathlib inputs

[preservation of event probabilities](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Dynamics/Ergodic/MeasurePreserving.lean#L151) · [a square root](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Real/Sqrt.lean#L461)

## Example and review

The [example](../../examples/ProductScale.lean) derives ratio consistency for a geometric mean of two estimates. Run `python3 scripts/check.py dev examples/ProductScale.lean`.

Native proof. Development API. Independent review pending.
