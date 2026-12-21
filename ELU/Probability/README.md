# Probability

[All subjects](../../docs/results/README.md) · [Gaussian methods](Gaussian/README.md) · [Asymptotics](../Asymptotics) · [Statistics](../Statistics)

| Subject | Source and guide |
|---|---|
| Conditional expectations and events | [Conditional](Conditional) · [Conditioning and independent inputs](../../docs/results/topics/conditional.md) |
| Distribution functions, atomlessness and mixtures | [Distributions](Distributions) · [Distributional approximation](../../docs/results/topics/normal.md) |
| Bounds for products, moment norms and exponential moments | [Moments](Moments) · [Probability and moment inequalities](../../docs/results/topics/inequalities.md) |
| Replacements and product measures | [Resampling](Resampling) · [Resampling and finite populations](../../docs/results/topics/resampling.md) |
| Finite-order and first-order projections | [FiniteOrder](FiniteOrder) · [FirstOrder](FirstOrder) · [Dependent sums](../../docs/results/topics/dependent-sums.md) |
| Gaussian laws and functionals | [Gaussian](Gaussian/README.md) · [Gaussian vectors and arrays](../../docs/results/topics/arrays.md) |

## Individual modules

Each heading links to the assumptions and examples for a group of related modules. Follow a module name to read its Lean source.

**[Probability representation utilities](../../docs/results/P1-probability-utilities.md)**

[ArrayFilter](ArrayFilter.lean) · [ConditionalApproximation](ConditionalApproximation.lean) · [ConditionalLaw](ConditionalLaw.lean) · [Convergence](Convergence.lean)

**[Conditional Gaussian transfer](../../docs/results/P2-conditional-transfer.md)**

[ConditionalCoverage](ConditionalCoverage.lean) · [ConditionalInterval](ConditionalInterval.lean) · [ConditionalRareEvents](ConditionalRareEvents.lean) · [ConditionalTransfer](ConditionalTransfer.lean) · [GaussianInterval](GaussianInterval.lean) · [GaussianSmoothing](GaussianSmoothing.lean)

**[Order-two U-statistics](../../docs/results/P3-u-statistics.md)**

[Hoeffding](Hoeffding.lean) · [UStatistic](UStatistic.lean)

**[Conditional Efron–Stein](../../docs/results/P4-efron-stein.md)**

[EfronStein](EfronStein.lean) · [MixedReplacement](MixedReplacement.lean) · [Replacement](Replacement.lean) · [ThirdEfronStein](ThirdEfronStein.lean)

**[Quadratic forms](../../docs/results/P5-quadratic-forms.md)**

[QuadraticForm](QuadraticForm.lean) · [QuadraticMGF](QuadraticMGF.lean) · [QuadraticTail](QuadraticTail.lean) · [QuadraticUpdate](QuadraticUpdate.lean)

**[Common conditional means](../../docs/results/P6-conditional-law.md)**

[ConditionalMeanLaw](ConditionalMeanLaw.lean)

**[Directed order-three projections](../../docs/results/P7-triple-projection.md)**

[TripleProjection](TripleProjection.lean)

**[Weighted centered sums](../../docs/results/P8-weighted-projection.md)**

[WeightedProjection](WeightedProjection.lean)

**[Martingale approximation conditional on independent information](../../docs/results/P9-martingale-approximation.md)**

[BoundedCompletion](BoundedCompletion.lean) · [ConvolutionSmoothing](ConvolutionSmoothing.lean) · [FourthMomentTransfer](FourthMomentTransfer.lean) · [GaussianScale](GaussianScale.lean) · [Haeusler](Haeusler.lean) · [MartingaleApproximation](MartingaleApproximation.lean) · [MartingaleFourth](MartingaleFourth.lean) · [MartingaleTruncation](MartingaleTruncation.lean) · [PredictableVariance](PredictableVariance.lean) · [VarianceBarrier](VarianceBarrier.lean) · [VarianceCompletion](VarianceCompletion.lean)

**[Gaussian Taylor bounds and concentration](../../docs/results/P10-gaussian-bounds.md)**

[GaussianConcentration](GaussianConcentration.lean) · [GaussianTaylor](GaussianTaylor.lean) · [GaussianVariance](GaussianVariance.lean)

**[Finite martingale isometry and maximal inequalities](../../docs/results/P11-martingale-maximal.md)**

[MartingaleIsometry](MartingaleIsometry.lean) · [MartingaleMaximal](MartingaleMaximal.lean)

**[Permutation moments and sampling](../../docs/results/P12-permutation-moments.md)**

[FiniteSampling](FiniteSampling.lean) · [HalfMean](HalfMean.lean) · [PermutationMoments](PermutationMoments.lean)

**[Finite-order bilinear inequality](../../docs/results/P13-finite-order-bilinear.md)**

[FiniteOrderBilinear](FiniteOrderBilinear.lean)

**[Variance of first-order weighted quadratic forms](../../docs/results/P14-first-order-variance.md)**

[FirstOrderVariance](FirstOrderVariance.lean)

**[Finite regression and conditional moments](../../docs/results/R1-regression-moments.md)**

[ConditionalExpectation](ConditionalExpectation.lean) · [ConditionalVariance](ConditionalVariance.lean) · [IndependentVariance](IndependentVariance.lean)
