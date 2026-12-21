# Results and examples

Choose a subject to find a statement, its assumptions, the Lean declaration and worked examples. Each guide separates **principal results**, **supporting results** and **proof details**. These labels describe where to start reading. The cards record the scope and review status.

[Library layout](../ARCHITECTURE.md) · [Cited theorems](../LITERATURE.md) · [Identifier lookup](IDENTIFIERS.md) · [Import changes](../MIGRATION.md) · [Verification](../VERIFICATION.md)

## Estimation and inference

| Subject | Use it to |
|---|---|
| [Regression and projections](topics/regression.md) | Residualize a regressor, identify a Gaussian conditional law or bound a projection error. |
| [Statistical decision theory](topics/decision.md) | Decompose risk, match moments or obtain a minimax bound by testing. |
| [Estimation and selection](topics/selection.md) | Optimize over a finite set and bound regret or a change of decision. |
| [Empirical distributions and quantiles](topics/empirical.md) | Transfer an empirical CDF bound to a quantile or a Gaussian interquartile fit. |

## Probability and limits

| Subject | Use it to |
|---|---|
| [Conditioning and independent inputs](topics/conditional.md) | Condition on an independent input or compute a variance after random selection. |
| [Probability and moment inequalities](topics/inequalities.md) | Control moments, tails, maxima and concentration of sample covariances. |
| [Martingales and dependent sums](topics/dependent-sums.md) | Apply a martingale bound, project a U-statistic or control a dependent sum. |
| [Resampling and finite populations](topics/resampling.md) | Replace independent coordinates or average over permutations and matchings. |
| [Convergence and stochastic order](topics/convergence.md) | Take limits on changing probability spaces or transfer probabilistic orders. |
| [Normal approximation](topics/normal.md) | Approximate a CDF, smooth a distribution or transfer conditional coverage. |
| [Large and moderate deviations](topics/deviations.md) | Tilt a measure, prove a logarithmic tail rate or invert a threshold. |

## Gaussian methods

| Subject | Use it to |
|---|---|
| [Gaussian vectors and arrays](topics/arrays.md) | Construct a Gaussian array, identify Gram laws or control a projected Gram matrix. |
| [Gaussian moments and quadratic forms](topics/gaussian-moments.md) | Compute Gaussian products, moments of directions and quadratic-form transforms. |
| [Gaussian comparison and perturbations](topics/comparison.md) | Bound total variation, transport an event or change a covariance matrix. |
| [Gaussian chaos and covariance contractions](topics/chaos.md) | Expand a Gaussian functional or use symmetry to bound a covariance. |

## Mathematical tools

| Subject | Use it to |
|---|---|
| [Finite sums, matrices and inequalities](topics/support.md) | Sum over sparse indices, perturb a product or bound a weighted matrix sum. |

## Using a result

Open a guide and follow a declaration link. The source path gives the selective import. For example, [P122](P122-stochastic-order.md) treats stochastic order on varying spaces. The [second-moment example](../../examples/StochasticMoment.lean) shows how to discharge the hypotheses.

```lean
import ELU.Asymptotics.StochasticOrder.StochasticMoment

#check ELU.isBigOp_of_second
```

Use the [release or development revision](../../README.md) that contains the module you need. The [smoke example](../../examples/Smoke.lean) checks the package environment.
