# P38 · Gaussian comparison for characteristic functions

[Normal approximation](topics/normal.md) · [`charFun_sum_gaussian_error`](../../ELU/Asymptotics/NormalApproximation/CharacteristicComparison.lean)

For a finite independent family of centered real random variables let $v$ be the sum of second moments and $r$ the sum of third absolute moments, assumed finite. At every $t\ge 0$ the difference between the characteristic function of the sum and $\exp(-vt^2/2)$ has norm at most
$$
4rt^3\exp(-vt^2/2+rt^3).
$$
The estimate can be used with zero variances. Its useful range is where the quadratic term dominates.

## Proof blueprint

1. [ThirdMoment](../../ELU/Probability/Moments/ThirdMoment.lean) integrates the nonnegative expression $(|X|-u)^2(2|X|+u)$ with $u$ the root mean square. This gives $u^3\le E|X|^3$.
2. [CharacteristicTaylor](../../ELU/Analysis/Fourier/CharacteristicTaylor.lean) uses [the derivative and polynomial identities](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Measure/CharacteristicFunction/TaylorExpansion.lean#L106-L141) and [Taylor's norm remainder](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Calculus/Taylor.lean#L393-L396). The remainder is at most the third absolute moment times half the cubed frequency.
3. [GaussianEnvelope](../../ELU/Asymptotics/NormalApproximation/GaussianEnvelope.lean) uses [the exponential remainder](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Analysis/Complex/Exponential.lean#L566-L569) for a scaled standard deviation at most one. Above one it uses the unit bound. The common envelope is at least a half. [CharacteristicEnvelope](../../ELU/Asymptotics/NormalApproximation/CharacteristicEnvelope.lean) applies these estimates to one summand.
4. [CharacteristicComparison](../../ELU/Asymptotics/NormalApproximation/CharacteristicComparison.lean) combines the [independent characteristic function product](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Probability/Independence/CharacteristicFunction.lean#L210-L213) and [P37](P37-product-comparison.md). This follows the method of Feller, volume II, [XVI.5 (5.18)–(5.25)](L4-berry-esseen.md), with different numerical constants.

The [examples](../../examples/CharacteristicTaylor.lean) specialize the moment, Taylor and independent sum bounds to a standard normal. Native proofs by Codex. Independent human review pending.

Run `python3 scripts/check.py dev examples/CharacteristicTaylor.lean`.
