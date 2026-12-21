# P98 · Relative minimax risk and testing

[Statistical decision theory](topics/decision.md) · [`minimaxRMSE_twoPrior`](../../ELU/Statistics/Decision/TwoPriorRisk.lean)

## Statement and proof

[RelativeRMSE](../../ELU/Statistics/Decision/RelativeRMSE.lean) defines the relative root mean square error for a positive real target using the extended nonnegative integral. The estimator ranges over all measurable real functions of the data, including those with infinite second moment. When the squared error is integrable, `relativeRMSE_eq` recovers the ordinary formula. A submodel can only decrease the infimum of worst risk.

For a measurable $T$, a positive target $a$, a separation $\Delta\ge 0$ and $0\le p\le P\{|T-a|\ge\Delta\}$, [Markov's inequality](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/MeasureTheory/Integral/Lebesgue/Markov.lean#L62) applied to the squared loss gives the lower bound $\Delta\sqrt p/a$. The threshold includes equality.

[TwoPriorRisk](../../ELU/Statistics/Decision/TwoPriorRisk.lean) uses [L11](L11-two-priors.md). For $0<F(\theta)\le B$ and any nonnegative $p$ strictly below $(1-\alpha-\beta_0-\beta_1)/2$, `minimaxRMSE_twoPrior` gives the lower bound $\Delta\sqrt p/B$. A [strict lower bound on the supremum](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/Order/ConditionallyCompleteLattice/Indexed.lean#L320) supplies a parameter for each estimator. Attainment is unnecessary.

The example checks both the risk of the constant zero estimator and a one-sixth lower bound for identical data laws with targets one and three.

## Checks

See the [example](../../examples/TwoPriorRisk.lean). Run `python3 scripts/check.py dev examples/TwoPriorRisk.lean`. Native proof. Development API. Independent review pending.
