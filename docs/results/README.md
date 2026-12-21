# Results and examples

Each result links to its assumptions, Lean declarations and proof notes. The examples compile against the pinned [Lean toolchain](../../lean-toolchain) and [dependencies](../../lake-manifest.json).

## Regression and conditional moments

| Result | Example |
|---|---|
| [Least squares, residualization and Frisch–Waugh–Lovell](R1-regression-moments.md) | [Two regressors and an intercept](../../examples/FWL.lean) |
| [Residual projection with one centered regressor](R2-residual-projection.md) | [Three observations](../../examples/ResidualProjection.lean) |
| [Conditional expectation and variance](R1-regression-moments.md) | [Variance decomposition](../../examples/ProbabilityConditionalVariance.lean) |
| [Common measurable conditional means](P6-conditional-law.md) | [Independent inputs](../../examples/ConditionalMeanLaw.lean) |

## Probability and asymptotics

| Result | Example |
|---|---|
| [Convergence on varying spaces and conditional CDFs](P1-probability-utilities.md) | [Array convergence](../../examples/ProbabilityConvergence.lean) |
| [Conditional Gaussian approximation and interval probabilities](P2-conditional-transfer.md) | [Shifted normals](../../examples/ConditionalTransfer.lean) |
| [Conditional martingale approximation](P9-martingale-approximation.md) | [Approximation](../../examples/MartingaleApproximation.lean) |
| [Haeusler’s fourth-moment bound](L1-haeusler.md) | [Martingale CLT bound](../../examples/Haeusler.lean) |
| [Gaussian regression with singular covariance](L2-muirhead.md) | [Duplicated regressors](../../examples/Muirhead.lean) |
| [Gaussian derivatives and concentration](P10-gaussian-bounds.md) | [Taylor bounds](../../examples/GaussianBounds.lean) |
| [Martingale isometry and Doob’s maximal inequality](P11-martingale-maximal.md) | [Partial sums](../../examples/Haeusler.lean) |
| [Root mean squared error and bias](P15-root-mean-square.md) | [Gaussian estimates](../../examples/RootMeanSquare.lean) |
| [Sample means and centered covariances](P16-sample-mean.md) | [Perfectly dependent observations](../../examples/SampleMean.lean) |
| [Simultaneous upper-tail thresholds](P17-tail-threshold.md) | [Dependent translates](../../examples/TailThreshold.lean) |
| [Finite products of Gaussian laws](P18-gaussian-product.md) | [Independent Gaussian coordinates](../../examples/GaussianProduct.lean) |
| [Atomlessness by conditioning and Gaussian products](P19-gaussian-atomless.md) | [Sum of squares](../../examples/GaussianAtomless.lean) |
| [Gaussian arrays with separable covariance](P20-gaussian-array.md) | [Replicated Gaussian rows](../../examples/GaussianArray.lean) |
| [Regression and Gaussian contrasts](P21-gaussian-contrasts.md) | [Nonzero projection rows](../../examples/GaussianContrasts.lean) |
| [Inverting logarithmic tail estimates](P22-log-tail-inversion.md) | [Exact Rayleigh tail](../../examples/LogTailInversion.lean) |
| [Scaled cumulants and exponential tilting](P23-scaled-cgf.md) | [Gaussian tilt](../../examples/ScaledCgf.lean) |
| [Moments of Gaussian products](P24-gaussian-product-mgf.md) | [Independent and perfectly correlated factors](../../examples/GaussianProductMGF.lean) |
| [Weighted moderate deviations](P25-weighted-moderate.md) | [Equal weights, varying correlation](../../examples/GaussianProductModerate.lean) |
| [Representation of Gaussian pairs](P26-gaussian-pair.md) | [Perfect negative correlation and zero variance](../../examples/GaussianPair.lean) |
| [Moderate deviations of Gram averages](P27-weighted-gram.md) | [Gaussian sample second moment](../../examples/WeightedGram.lean) |
| [Spectral and scale bounds](P28-residual-scales.md) | [Two correlated coordinates](../../examples/ResidualScales.lean) |
| [Absolute and conditional log rates](P29-conditional-log-rate.md) | [Bounded random Gaussian shift](../../examples/ConditionalLogRate.lean) |
| [Gaussian norm and coordinate tails](P30-gaussian-norm-tail.md) | [Singular column](../../examples/GaussianNormTail.lean) |
| [Covariance after centering](P31-centered-covariance.md) | [Independent unit variances](../../examples/CenteredCovariance.lean) |
| [Projected covariance perturbations](P32-projection-bounds.md) | [Three observations](../../examples/ProjectionBounds.lean) |
| [Gaussian logarithmic thresholds](P33-gaussian-log-threshold.md) | [Cubic bound](../../examples/GaussianLogThreshold.lean) |
| [Independent selection](P34-independent-selection.md) | [Replacing a screening rule](../../examples/IndependentSelection.lean) |
| [Row bounds for finite sums](P35-row-aggregation.md) | [Signed diagonal errors](../../examples/RowAggregation.lean) |
| [Uniform bound for a squared logarithm](P36-log-square-bound.md) | [Exponential and arbitrary baselines](../../examples/LogSquareBound.lean) |
| [Finite product comparison](P37-product-comparison.md) | [Signed product errors](../../examples/ProductComparison.lean) |
| [Characteristic function comparison](P38-characteristic-comparison.md) | [Gaussian expansion](../../examples/CharacteristicTaylor.lean) |
| [Fejér law](P39-fejer-law.md) | [Symmetric increments](../../examples/FejerLaw.lean) |
| [Fourier smoothing](P40-fourier-smoothing.md) | [A unit atom](../../examples/FourierSmoothing.lean) |
| [Derivatives of mixed affine moments](P41-affine-product-moment.md) | [Repeated coefficients](../../examples/AffineProductMoment.lean) |
| [Mixing two copies of a Gaussian vector](P42-gaussian-copies.md) | [Duplicated coordinates](../../examples/GaussianCopies.lean) |
| [Isserlis’ formula](L5-isserlis.md) | [One draw at every position](../../examples/Isserlis.lean) |
| [Moments of centered Gaussian products](P43-gaussian-product-third.md) | [Unequal variances](../../examples/GaussianProductThird.lean) |
| [Location, scale and two closed tails](P44-gaussian-location-scale.md) | [An atom at the threshold](../../examples/GaussianLocationScale.lean) |
| [Normal approximation of weighted Gram entries](P45-gaussian-gram-approximation.md) | [Averages of squares](../../examples/GaussianGramApproximation.lean) |
| [Covariance entries and variance factors](P46-covariance-entries.md) | [Identity matrix and perturbation](../../examples/CovarianceEntries.lean) |
| [Centered Gaussian vectors](P47-gaussian-vector.md) | [Summing and permuting coordinates](../../examples/GaussianVector.lean) |
| [Directions in a subspace](P48-projection-direction.md) | [Exchange by reflection](../../examples/ProjectionDirection.lean) |
| [Derivatives of quadratics and moments](P49-power-moment-derivative.md) | [Fourth moment and squared length](../../examples/PowerMomentDerivative.lean) |
| [Muirhead direction moments](L6-muirhead-direction.md) | [Fourth moment on a sphere](../../examples/MuirheadDirection.lean) |
| [Normalized Gaussian linear forms](P50-normalized-gaussian.md) | [Two coordinates](../../examples/NormalizedGaussian.lean) |
| [Products and real moment norms](P51-moment-norm.md) | [A shared factor](../../examples/MomentNorm.lean) |
| [Residual covariance moments](P52-residual-moment.md) | [Five Gaussian coordinates](../../examples/ResidualMoment.lean) |
| [Exact Gaussian Gram laws](P53-gaussian-gram-law.md) | [Weighted squares and zero scale](../../examples/GaussianGramLaw.lean) |
| [Conditioning weighted selection](P54-weighted-selection.md) | [Threshold depending on two arguments](../../examples/WeightedSelection.lean) |
| [Geometric mean expansion and weighted errors](P55-geometric-mean-expansion.md) | [Opposite changes](../../examples/GeometricMeanExpansion.lean) |
| [Cancellation over sparse complements](P56-complement-cancellation.md) | [Quadratic coordinate effects](../../examples/ComplementCancellation.lean) |
| [Likelihoods for Gaussian variance changes](P57-gaussian-variance-sample.md) | [Reciprocal changes](../../examples/GaussianVarianceSample.lean) |
| [Event moments from a local quadratic MGF](P58-quadratic-event-moment.md) | [Energy on a rare event](../../examples/QuadraticEventMoment.lean) |
| [Likelihood differentiation of a Gaussian event](P59-variance-event.md) | [Transferring variance between two samples](../../examples/VarianceEvent.lean) |
| [Transport of Gaussian event probabilities](P60-variance-transport.md) | [A rare event under opposite changes](../../examples/VarianceTransport.lean) |
| [Perturbation of a two-sided Gaussian Gram tail](P61-gaussian-gram-perturbation.md) | [A pure change in correlation](../../examples/GaussianGramPerturbation.lean) |
| [Normal comparison for perturbed Gram entries](P62-gram-normal-change.md) | [Two singular covariance matrices](../../examples/GramNormalChange.lean) |
| [Sparse rows with separate large-entry bounds](P63-sparse-large-entries.md) | [A squared row and a weighted response](../../examples/SparseLargeEntries.lean) |
| [Exponential remainders from weighted moment growth](P64-weighted-exponential.md) | [A perturbation that is its own weight](../../examples/WeightedExponential.lean) |
| [Two Gram tails and a random reference comparison](P65-gaussian-gram-reference.md) | [A fluctuating correlation](../../examples/GoodEventComparison.lean) |
| [A conditional standard deviation comparison](P66-variance-components.md) | [An oracle with a matching conditional mean](../../examples/VarianceComponents.lean) |
| [Covariance of screened Gaussian products](P67-selected-gaussian-products.md) | [Gaussian squares and row energies](../../examples/SelectedGaussianProducts.lean) |
| [Sparse support and pair contractions](P68-pair-contractions.md) | [Diagonal support and row bounds](../../examples/PairContractions.lean) |
| [Conditional expectations and norms of pair averages](P69-pair-average.md) | [Conditional centering and diagonal support](../../examples/PairAverage.lean) |
| [Gaussian products with squared weights](P70-squared-weight.md) | [Repeated Gaussian coordinate](../../examples/SquaredWeight.lean) |
| [Local exponential comparison in second moment norm](P71-weighted-local-norm.md) | [Quadratic remainder with random scale](../../examples/WeightedLocalNorm.lean) |
| [Entropy bounds for exponential tests](P72-entropy-test.md) | [Mean shifts and divergence](../../examples/EntropyTest.lean) |
| [Diagonal Gaussian likelihood and divergence](P73-diagonal-gaussian.md) | [Two variances and the lower cutoff](../../examples/DiagonalGaussian.lean) |
| [Pinsker for exponential densities](L7-pinsker.md) | [Comparison to unit variance](../../examples/Pinsker.lean) |
| [Gaussian total variation](L8-gaussian-tv.md) | [One variance changes](../../examples/GaussianTV.lean) |
| [Gaussian array comparison](P74-gaussian-array-comparison.md) | [Variance perturbation in four observations](../../examples/GaussianArrayComparison.lean) |
| [Conditional pair variance](P75-conditional-pair-variance.md) | [Bernoulli variance given an independent input](../../examples/ConditionalPairVariance.lean) |
| [Gaussian blocks and fourth moments](P76-gaussian-blocks-comparison.md) | [A two-row comparison and a product moment sum](../../examples/GaussianBlocksComparison.lean) |
| [Measurability and range of Gaussian event covariances](P77-gaussian-array-parameter.md) | [A variance passing through zero](../../examples/GaussianArrayParameter.lean) |
| [Exponential moments of clipped blocks](P78-block-moments.md) | [Endpoint values and the fourth power](../../examples/BlockMoments.lean) |
| [Sums over two ordered pairs](P79-quad-partition.md) | [Two labels and reversed pairs](../../examples/QuadPartition.lean) |
| [Gram block marginals and equal pairs](P80-gram-block-marginals.md) | [An independent pair and a diagonal matrix](../../examples/GramBlockMarginals.lean) |
| [Exponential vectors and Laplace uniqueness](P81-wick-exponential.md) | [Orthogonality to every tilt](../../examples/WickExponential.lean) |
| [Tensor powers of Euclidean contractions](P82-tensor-transfer.md) | [Averaging two coordinates](../../examples/TensorTransfer.lean) |
| [Homogeneous Gaussian coefficients](P83-gaussian-coefficients.md) | [Tilt and reflected tilt](../../examples/GaussianCoefficients.lean) |
| [Finite Gaussian chaos transfer](L9-janson.md) | [Identical vectors](../../examples/Janson.lean) |
| [Even Gaussian covariance contraction](L10-veraar.md) | [A symmetrized tilt](../../examples/Veraar.lean) |
| [Two fuzzy hypotheses in total variation](L11-two-priors.md) | [Identical data laws at separated parameters](../../examples/TwoPriors.lean) |
| [Characteristic function of a Gaussian quadratic form](L12-muirhead-quadratic.md) | [A singular Gaussian input](../../examples/MuirheadQuadratic.lean) |
| [Contraction of even Gaussian row events](P84-gaussian-row-events.md) | [A diagonal pair on independent rows](../../examples/GramCovarianceContraction.lean) |
| [Sparse triple sums with repeated labels](P85-sparse-triple.md) | [Triples with a coincident label](../../examples/SparseTriple.lean) |
| [Gaussian event derivatives in diagonal coordinates](P86-diagonal-covariance.md) | [Thresholds with one shared coordinate](../../examples/DiagonalCovariance.lean) |
| [Taylor expansion of Gaussian Gram covariances](P87-gram-covariance-taylor.md) | [Correlation changes on overlapping pairs](../../examples/GramCovarianceTaylor.lean) |
| [Centered sums over sparse triples](P88-triple-cancellation.md) | [Removing the diagonals of a centered sum](../../examples/TripleCancellation.lean) |
| [Changes and interactions of Gaussian tensor transfers](P89-tensor-difference.md) | [Differences on degrees two and above](../../examples/TensorDifference.lean) |
| [Cross changes in paired Gaussian arrays](P90-cross-estimates.md) | [A single correlation with a probability envelope](../../examples/CrossEstimates.lean) |
| [Endpoint bounds for Gaussian event probabilities](P91-array-endpoints.md) | [Fixed variances](../../examples/ArrayEndpoints.lean) |
| [Second moment bounds for Gaussian smoothing](P92-gaussian-smoothing.md) | [Conditional threshold](../../examples/NoiseVariation.lean) |
| [Changing both margins of paired Gaussian arrays](P93-marginal-variation.md) | [One cross correlation](../../examples/MarginalVariation.lean) |
| [Diagonal score coefficients under a row reflection](P94-score-reflection.md) | [Off-diagonal cancellation](../../examples/ScoreComponents.lean) |
| [Gaussian marginal estimates in covariance units](P95-marginal-endpoints.md) | [Unit variances](../../examples/SingleMarginChange.lean) |
| [Cross weights and sparse completions of ordered pairs](P96-sparse-cross-sums.md) | [Restriction after cancellation](../../examples/SparseCrossRate.lean) |
| [Interaction sums for a two by two cross block](P97-cross-interaction.md) | [Entrywise perturbation](../../examples/InteractionAverage.lean) |
| [Relative minimax risk and testing](P98-relative-rmse.md) | [Indistinguishable positive targets](../../examples/TwoPriorRisk.lean) |
| [Positive laws with matched higher moments](P99-matched-moments.md) | [Two orders and separation after sampling](../../examples/MatchedMoments.lean) |
| [Permutation averages in the word basis](P100-permutation-coefficient.md) | [A single color](../../examples/PermutationCoefficient.lean) |
| [Uniform matching coefficients](P101-matching-coefficients.md) | [One and two edges](../../examples/Matching.lean) |
| [Exponential series with matching higher moments](P102-matched-series.md) | [Comparison of Laplace transforms](../../examples/MatchedSeries.lean) |
| [Test bounds from Wick series](P103-wick-series.md) | [Identification of the white law](../../examples/WickSeries.lean) |
| [A signed Gaussian matching series](P104-matching-laplace.md) | [A four-vertex contrast](../../examples/MatchingLaplace.lean) |
| [Finite mixtures under common randomization](P105-finite-mixture.md) | [Fair binary mixture](../../examples/FiniteMixture.lean) |
| [Gaussian matching experiment](P106-matching-experiment.md) | [Adding an arbitrary independent covariance](../../examples/MatchingExperiment.lean) |
| [Telescoping over finite product laws](P107-layer-telescoping.md) | [Exact equality after label averaging](../../examples/LayerTelescoping.lean) |
| [Gaussian comparison across matching layers](P108-matching-layers.md) | [Two layers with possible repetition](../../examples/MatchingLayers.lean) |
| [Increasing the variances of independent normals](P109-variance-inflation.md) | [A growing baseline variance](../../examples/VarianceInflation.lean) |
| [Gaussian means and the constant direction](P110-constant-noise.md) | [Unit-variance shared means](../../examples/ConstantNoise.lean) |
| [Full-data distance for matching priors](P111-matching-distance.md) | [Finite product prior and row sum](../../examples/MatchingDistance.lean) |
| [Restricted matching observations](P112-matching-restriction.md) | [Deleting the first vertex](../../examples/RestrictedExperiment.lean) |
| [Testing affine means with auxiliary labels](P113-label-testing.md) | [Uninformative observations](../../examples/LabelTesting.lean) |
| [Minimax relative error for matching covariances](P114-matching-minimax.md) | [Any estimator after deletion](../../examples/MatchingMinimax.lean) |
| [Logarithmic integer orders](P115-logarithmic-order.md) | [Two remainders at one order](../../examples/LogarithmicOrder.lean) |
| [Convergence of the matching experiment comparison](P116-matching-convergence.md) | [Even and odd ambient sizes](../../examples/MatchingConvergence.lean) |
| [Gaussian false negatives and logarithmic thresholds](P117-gaussian-miss.md) | [Unit and unknown signals](../../examples/GaussianMiss.lean) |
| [Logarithms of inverse scales](P118-log-inverse-comparison.md) | [Reciprocal dimension](../../examples/LogInverseComparison.lean) |
| [Greatest finite optimizers](P119-finite-optimizer.md) | [Tied scores and random objectives](../../examples/FiniteOptimizer.lean) |
| [Monotone scores and signed tails](P120-signed-tails.md) | [Three levels with signed weights](../../examples/SignedTails.lean) |
| [Two-sided Gaussian power with increasing variance](P121-gaussian-power.md) | [Power compared with the null](../../examples/GaussianPower.lean) |
| [Stochastic order on varying sample spaces](P122-stochastic-order.md) | [Data-dependent selection](../../examples/StochasticOrder.lean) |
| [Regret bounds from calibrated finite scores](P123-calibrated-choice.md) | [A deterministic penalty](../../examples/CalibratedRegret.lean) |
| [Weighted root mean squares](P124-weighted-rms.md) | [Simultaneous perturbation](../../examples/WeightedRMS.lean) |
| [Coercivity of a contrast penalty](P125-penalty-gap.md) | [Spread covering the scale](../../examples/PenaltyGap.lean) |
| [Sample correlation and covariance concentration](P126-sample-correlation.md) | [Variance ratio and separation](../../examples/SampleCorrelation.lean) |
| [Gaussian quadratic forms with independent coefficients](P127-gaussian-quadratic.md) | [Squared norm and independent selection](../../examples/GaussianQuadratic.lean) |
| [Fourth moment of a Gaussian quadratic form](P128-gaussian-quadratic-fourth.md) | [Difference of correlated squares](../../examples/GaussianQuadraticFourth.lean) |
| [Dispersion of correlated Gaussian quadratic forms](P129-quadratic-block.md) | [Independent columns](../../examples/QuadraticBlock.lean) |
| [Averaging mean and variance errors over cyclic blocks](P130-cyclic-blocks.md) | [Blocks of three out of seven](../../examples/CyclicBlocks.lean) |
| [Independent finite selection of quadratic forms](P131-matrix-choice.md) | [A random diagonal mask](../../examples/MatrixChoice.lean) |
| [Population regression on nested blocks](P132-block-regression.md) | [Adding a regressor](../../examples/BlockRegression.lean) |
| [Gaussian inner products near a threshold](P133-gram-band.md) | [Independent random direction](../../examples/GramBand.lean) |
| [Gram changes after block regression](P134-residual-gram-tail.md) | [Two removed coordinates](../../examples/ResidualGramTail.lean) |
| [Crossings under two block regressions](P135-threshold-crossing.md) | [Rounding and rare exceedances](../../examples/ThresholdCrossing.lean) |
| [Cost of a change of selection matrix](P136-selection-cost.md) | [Changing a sparse graph](../../examples/SelectionCost.lean) |
| [Quadratic mixtures and weighted contrasts](P137-random-contrasts.md) | [A random subset of fixed size](../../examples/QuadraticMixture.lean) |
| [Lower bound for the variance after centering a selection matrix](P138-selection-energy.md) | [Selections on disjoint pairs](../../examples/SelectionEnergy.lean) |
| [Joint tails of two Gaussian Gram entries sharing a row](P139-shared-gram.md) | [Three independent rows and equal weights](../../examples/SharedGram.lean) |
| [Conditional covariance of changes in weighted selections](P140-conditional-crossing.md) | [Covariance bound from either crossing probability](../../examples/ConditionalCrossing.lean) |
| [Selection changes after row transformations](P141-projected-gram-tail.md) | [A bound for the transformed entry](../../examples/ProjectedGramTail.lean) |
| [Local covariance bounds for regression](P142-residual-load.md) | [A lower bound on fitted variance](../../examples/ResidualLoad.lean) |
| [Linear and quadratic bounds for Gram selection changes](P143-gram-selection-bound.md) | [Covariance with a diagonal change](../../examples/GramSelectionBound.lean) |
| [Squared transforms and determinant bounds](P144-square-characteristic.md) | [Nonvanishing and modulus estimates](../../examples/SquareCharacteristic.lean) |
| [Determinant changes and continuous inverse square roots](P145-determinant-slope.md) | [Two independent factors](../../examples/InverseSquareSlope.lean) |
| [Taylor bounds for quadratic characteristic functions](P146-array-transform-taylor.md) | [Cancellation at a common reference point](../../examples/ArrayTransformTaylor.lean) |
| [Joint Fourier remainder for two Gram entries](P147-gram-pair-taylor.md) | [Coincident first rows](../../examples/GramPairTaylor.lean) |
| [Open-square comparisons by Fourier inversion](P148-rectangle-comparison.md) | [Comparing two laws](../../examples/FejerRectangle.lean) |
| [Mixed change of two Gram probabilities with a common row](P149-shared-cosine.md) | [Splitting a shared row](../../examples/SharedCosine.lean) |
| [Change of two threshold indicators with one row in common](P150-shared-gram-transfer.md) | [A common Gaussian array](../../examples/SharedGramTransfer.lean) |
| [Weighted cancellation over distinct triples](P151-weighted-triple.md) | [Centered correction](../../examples/WeightedTriple.lean) |
| [Finite changes of even tensor interactions](P152-signed-insertion.md) | [Exact degree-two cancellation](../../examples/SignedInsertion.lean) |
| [Change of a Gaussian cross interaction at identity margins](P153-identity-interaction.md) | [Two Gram thresholds](../../examples/IdentityInteraction.lean) |
| [Marginal terms in a covariance rectangle](P154-marginal-rectangle.md) | [Fixed cross block](../../examples/MarginalRectangle.lean) |
| [Changes at one cross correlation](P155-single-rectangle.md) | [Zero initial correlation](../../examples/SingleRectangle.lean) |
| [Four single-entry corrections](P156-pair-rectangle.md) | [Order at independence](../../examples/PairRectangle.lean) |
| [Summable bounds for two Gaussian pairs](P157-pair-rectangle-rate.md) | [A single original cross position](../../examples/PairRectangleRate.lean) |
| [Positional corrections for Gram covariances](P158-gram-pair-rectangle.md) | [Four independent rows](../../examples/GramPairRectangle.lean) |
| [Completing the ordered four-row sum](P159-quad-rate.md) | [Products of two entries](../../examples/QuadRate.lean) |
| [Weighted four-row sums after centering](P160-positional-rate.md) | [Positional cancellation under the integral](../../examples/PositionalRate.lean) |
| [Distinct rows in a weighted Gram comparison](P161-gram-four-rate.md) | [Common deterministic load](../../examples/GramFourRate.lean) |
| [Log ratios under probabilistic comparison](P162-probability-log.md) | [A deterministic factor of two](../../examples/ProbabilityLog.lean) |
| [Gaussian interquartile fit](P163-gaussian-iqr.md) | [Ties at a jump](../../examples/GaussianIQR.lean) |
| [Empirical CDF transfer by mean square error](P164-empirical-transfer.md) | [A transferred Gaussian fit](../../examples/EmpiricalTransfer.lean) |
| [Empirical distributions of sparsely dependent pairs](P165-sparse-empirical-cdf.md) | [Independent rows](../../examples/GaussianEmpiricalCDF.lean) |
| [Frobenius error of a projection](P166-frobenius-projection.md) | [Two removed directions](../../examples/ResidualComplement.lean) |
| [Gaussian Gram matrix second moment](P167-gram-second-moment.md) | [Identity covariances](../../examples/GramSecondMoment.lean) |
| [Independent random Gram projection](P168-independent-gram-projection.md) | [Random centered regressor](../../examples/IndependentGramProjection.lean) |
| [Normal approximation at zero row correlation](P169-null-gram-cdf.md) | [True variance](../../examples/NullGramCDF.lean) |
| [Ratio consistency with a logarithmic factor](P170-log-product-scale.md) | [Fixed multiple of the target](../../examples/LogProductScale.lean) |
| [Gärtner–Ellis with a quadratic limit](L3-gartner-ellis.md) | [Normal tail exponent](../../examples/GartnerEllis.lean) |
| [Berry–Esseen for independent summands](L4-berry-esseen.md) | [Independent standard normals](../../examples/BerryEsseen.lean) |

## Projections, resampling and moment bounds

| Result | Example |
|---|---|
| [Order-two U-statistics and Hoeffding decomposition](P3-u-statistics.md) | [Projection](../../examples/UStatistic.lean) |
| [Directed order-three sums](P7-triple-projection.md) | [Remainder bound](../../examples/TripleProjection.lean) |
| [Weighted centered sums](P8-weighted-projection.md) | [Unequal weights](../../examples/WeightedProjection.lean) |
| [Conditional Efron–Stein inequalities](P4-efron-stein.md) | [Coordinate replacement](../../examples/EfronStein.lean) |
| [Permutation moments and sampling](P12-permutation-moments.md) | [Permutations](../../examples/PermutationMoments.lean) |
| [Quadratic forms](P5-quadratic-forms.md) | [Moments and tails](../../examples/QuadraticForm.lean) |
| [Finite-order bilinear inequality](P13-finite-order-bilinear.md) | [Local functions](../../examples/FiniteOrderBilinear.lean) |
| [First-order variance inequality](P14-first-order-variance.md) | [Additive rows](../../examples/FirstOrderVariance.lean) |

See the [literature guide](../LITERATURE.md) for citations and the [registry](../../registry/results.json) for the complete declaration inventory.
