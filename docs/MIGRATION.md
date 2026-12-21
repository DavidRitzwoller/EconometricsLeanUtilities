# Changed development imports

[Subjects](results/README.md) · [Identifier lookup](results/IDENTIFIERS.md) · [Layout](ARCHITECTURE.md)

The 88 modules of [v0.2.1](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/tree/v0.2.1) retain their import paths. All literature families retain their directories. This page maps selective imports from [the earlier development tree](https://github.com/DavidRitzwoller/EconometricsLeanUtilities/blob/3d342745eedb8f8aed4e935bce3465399180b7b5/ELU.lean) to their current locations. Search for the old module name, then use the new path with `import`. Retained declarations keep their Lean names.

If an existing build still contains modules from the earlier tree, use a fresh package build before replay. LeanChecker includes every compiled module under the requested prefix, even one whose source has moved.

## Results extracted from specialized calculations

The following general results remain available under the original names. The [reserved identifiers](results/IDENTIFIERS.md#reserved-identifiers) give access to historical material that is specific to a particular application.

| Declaration | Current import |
|---|---|
| `ELU.InCovBall.sign` | [`ELU.Probability.Gaussian.CharacteristicFunctions.SignCovariance`](../ELU/Probability/Gaussian/CharacteristicFunctions/SignCovariance.lean) |
| `ELU.abs_signCov_sub` | [`ELU.Probability.Gaussian.CharacteristicFunctions.SignCovariance`](../ELU/Probability/Gaussian/CharacteristicFunctions/SignCovariance.lean) |
| `ELU.eventCov_compl_compl` | [`ELU.Probability.Conditional.EventCovariance`](../ELU/Probability/Conditional/EventCovariance.lean) |
| `ELU.gaussianCoeff_norm_le` | [`ELU.Probability.Gaussian.Chaos.ProjectedChaos`](../ELU/Probability/Gaussian/Chaos/ProjectedChaos.lean) |
| `ELU.matchMatrix_hermitian` | [`ELU.Algebra.Permutations.UniformMatching`](../ELU/Algebra/Permutations/UniformMatching.lean) |
| `ELU.meanProjection` | [`ELU.Algebra.Projections.MeanProjection`](../ELU/Algebra/Projections/MeanProjection.lean) |
| `ELU.meanProjection_hermitian` | [`ELU.Algebra.Projections.MeanProjection`](../ELU/Algebra/Projections/MeanProjection.lean) |
| `ELU.meanProjection_mulVec` | [`ELU.Algebra.Projections.MeanProjection`](../ELU/Algebra/Projections/MeanProjection.lean) |
| `ELU.meanProjection_psd` | [`ELU.Algebra.Projections.MeanProjection`](../ELU/Algebra/Projections/MeanProjection.lean) |
| `ELU.mean_square_change` | [`ELU.Statistics.Decision.RootMeanSquare`](../ELU/Statistics/Decision/RootMeanSquare.lean) |
| `ELU.projectedChaos` | [`ELU.Probability.Gaussian.Chaos.ProjectedChaos`](../ELU/Probability/Gaussian/Chaos/ProjectedChaos.lean) |
| `ELU.projectedChaos_norm_le` | [`ELU.Probability.Gaussian.Chaos.ProjectedChaos`](../ELU/Probability/Gaussian/Chaos/ProjectedChaos.lean) |
| `ELU.projectedChaos_wick` | [`ELU.Probability.Gaussian.Chaos.ProjectedChaos`](../ELU/Probability/Gaussian/Chaos/ProjectedChaos.lean) |
| `ELU.rowGram` | [`ELU.Algebra.Matrices.RowGram`](../ELU/Algebra/Matrices/RowGram.lean) |
| `ELU.signCov` | [`ELU.Probability.Gaussian.CharacteristicFunctions.SignCovariance`](../ELU/Probability/Gaussian/CharacteristicFunctions/SignCovariance.lean) |
| `ELU.signCov_apply` | [`ELU.Probability.Gaussian.CharacteristicFunctions.SignCovariance`](../ELU/Probability/Gaussian/CharacteristicFunctions/SignCovariance.lean) |
| `ELU.signCov_eq` | [`ELU.Probability.Gaussian.CharacteristicFunctions.SignCovariance`](../ELU/Probability/Gaussian/CharacteristicFunctions/SignCovariance.lean) |
| `ELU.signCov_psd` | [`ELU.Probability.Gaussian.CharacteristicFunctions.SignCovariance`](../ELU/Probability/Gaussian/CharacteristicFunctions/SignCovariance.lean) |
| `ELU.sparse_edge_weight` | [`ELU.Algebra.FiniteSums.SparseWeights`](../ELU/Algebra/FiniteSums/SparseWeights.lean) |
| `ELU.sparse_two_level_row` | [`ELU.Algebra.FiniteSums.SparseWeights`](../ELU/Algebra/FiniteSums/SparseWeights.lean) |
| `ELU.sqrt_sq_add_transfer` | [`ELU.Statistics.Decision.WeightedRMS`](../ELU/Statistics/Decision/WeightedRMS.lean) |

## Import lookup

<details>
<summary>Algebra (68)</summary>

| Earlier import | Current import |
|---|---|
| `ELU.Algebra.AbsoluteRowBound` | [`ELU.Algebra.Projections.AbsoluteRowBound`](../ELU/Algebra/Projections/AbsoluteRowBound.lean) |
| `ELU.Algebra.ColoredWords` | [`ELU.Algebra.Permutations.ColoredWords`](../ELU/Algebra/Permutations/ColoredWords.lean) |
| `ELU.Algebra.ComplementCancellation` | [`ELU.Algebra.FiniteSums.ComplementCancellation`](../ELU/Algebra/FiniteSums/ComplementCancellation.lean) |
| `ELU.Algebra.CrossSupport` | [`ELU.Algebra.FiniteSums.CrossSupport`](../ELU/Algebra/FiniteSums/CrossSupport.lean) |
| `ELU.Algebra.FrobeniusCongruence` | [`ELU.Algebra.Matrices.FrobeniusCongruence`](../ELU/Algebra/Matrices/FrobeniusCongruence.lean) |
| `ELU.Algebra.FrobeniusProjection` | [`ELU.Algebra.Projections.FrobeniusProjection`](../ELU/Algebra/Projections/FrobeniusProjection.lean) |
| `ELU.Algebra.LayerCovariance` | [`ELU.Algebra.Matrices.LayerCovariance`](../ELU/Algebra/Matrices/LayerCovariance.lean) |
| `ELU.Algebra.Matching` | [`ELU.Algebra.Permutations.Matching`](../ELU/Algebra/Permutations/Matching.lean) |
| `ELU.Algebra.OrbitWeights` | [`ELU.Algebra.Permutations.OrbitWeights`](../ELU/Algebra/Permutations/OrbitWeights.lean) |
| `ELU.Algebra.PairContractions` | [`ELU.Algebra.FiniteSums.PairContractions`](../ELU/Algebra/FiniteSums/PairContractions.lean) |
| `ELU.Algebra.PermutationPower` | [`ELU.Algebra.Permutations.PermutationPower`](../ELU/Algebra/Permutations/PermutationPower.lean) |
| `ELU.Algebra.PrincipalDeletion` | [`ELU.Algebra.Matrices.PrincipalDeletion`](../ELU/Algebra/Matrices/PrincipalDeletion.lean) |
| `ELU.Algebra.ProjectedSquareRoot` | [`ELU.Algebra.Projections.ProjectedSquareRoot`](../ELU/Algebra/Projections/ProjectedSquareRoot.lean) |
| `ELU.Algebra.QuadAverage` | [`ELU.Algebra.FiniteSums.QuadAverage`](../ELU/Algebra/FiniteSums/QuadAverage.lean) |
| `ELU.Algebra.QuadCancellation` | [`ELU.Algebra.FiniteSums.QuadCancellation`](../ELU/Algebra/FiniteSums/QuadCancellation.lean) |
| `ELU.Algebra.QuadCross` | [`ELU.Algebra.FiniteSums.QuadCross`](../ELU/Algebra/FiniteSums/QuadCross.lean) |
| `ELU.Algebra.QuadPartition` | [`ELU.Algebra.FiniteSums.QuadPartition`](../ELU/Algebra/FiniteSums/QuadPartition.lean) |
| `ELU.Algebra.ReflectionMatrix` | [`ELU.Algebra.Projections.ReflectionMatrix`](../ELU/Algebra/Projections/ReflectionMatrix.lean) |
| `ELU.Algebra.RepeatedOperator` | [`ELU.Algebra.TensorProducts.RepeatedOperator`](../ELU/Algebra/TensorProducts/RepeatedOperator.lean) |
| `ELU.Algebra.ResidualComplement` | [`ELU.Algebra.Projections.ResidualComplement`](../ELU/Algebra/Projections/ResidualComplement.lean) |
| `ELU.Algebra.RowAggregation` | [`ELU.Algebra.FiniteSums.RowAggregation`](../ELU/Algebra/FiniteSums/RowAggregation.lean) |
| `ELU.Algebra.RunEnds` | [`ELU.Algebra.Permutations.RunEnds`](../ELU/Algebra/Permutations/RunEnds.lean) |
| `ELU.Algebra.SharedPairSum` | [`ELU.Algebra.FiniteSums.SharedPairSum`](../ELU/Algebra/FiniteSums/SharedPairSum.lean) |
| `ELU.Algebra.SparseLargeEntries` | [`ELU.Algebra.FiniteSums.SparseLargeEntries`](../ELU/Algebra/FiniteSums/SparseLargeEntries.lean) |
| `ELU.Algebra.TripleCancellation` | [`ELU.Algebra.FiniteSums.TripleCancellation`](../ELU/Algebra/FiniteSums/TripleCancellation.lean) |
| `ELU.Algebra.UniformMatching` | [`ELU.Algebra.Permutations.UniformMatching`](../ELU/Algebra/Permutations/UniformMatching.lean) |
| `ELU.Algebra.WeightedTriple` | [`ELU.Algebra.FiniteSums.WeightedTriple`](../ELU/Algebra/FiniteSums/WeightedTriple.lean) |
| `ELU.Analysis.ExponentialTensor` | [`ELU.Algebra.TensorProducts.ExponentialTensor`](../ELU/Algebra/TensorProducts/ExponentialTensor.lean) |
| `ELU.Analysis.HilbertBlocks` | [`ELU.Algebra.TensorProducts.HilbertBlocks`](../ELU/Algebra/TensorProducts/HilbertBlocks.lean) |
| `ELU.Analysis.InsertionBound` | [`ELU.Algebra.TensorProducts.InsertionBound`](../ELU/Algebra/TensorProducts/InsertionBound.lean) |
| `ELU.Analysis.InsertionInteraction` | [`ELU.Algebra.TensorProducts.InsertionInteraction`](../ELU/Algebra/TensorProducts/InsertionInteraction.lean) |
| `ELU.Analysis.MatrixBoundSum` | [`ELU.Algebra.TensorProducts.MatrixBoundSum`](../ELU/Algebra/TensorProducts/MatrixBoundSum.lean) |
| `ELU.Analysis.MatrixContraction` | [`ELU.Algebra.TensorProducts.MatrixContraction`](../ELU/Algebra/TensorProducts/MatrixContraction.lean) |
| `ELU.Analysis.PairedWords` | [`ELU.Algebra.Permutations.PairedWords`](../ELU/Algebra/Permutations/PairedWords.lean) |
| `ELU.Analysis.PermutationCoefficient` | [`ELU.Algebra.Permutations.PermutationCoefficient`](../ELU/Algebra/Permutations/PermutationCoefficient.lean) |
| `ELU.Analysis.SignedInsertion` | [`ELU.Algebra.TensorProducts.SignedInsertion`](../ELU/Algebra/TensorProducts/SignedInsertion.lean) |
| `ELU.Analysis.SignedTensorChange` | [`ELU.Algebra.TensorProducts.SignedTensorChange`](../ELU/Algebra/TensorProducts/SignedTensorChange.lean) |
| `ELU.Analysis.SignedWordChange` | [`ELU.Algebra.TensorProducts.SignedWordChange`](../ELU/Algebra/TensorProducts/SignedWordChange.lean) |
| `ELU.Analysis.TensorDifference` | [`ELU.Algebra.TensorProducts.TensorDifference`](../ELU/Algebra/TensorProducts/TensorDifference.lean) |
| `ELU.Analysis.TensorTransfer` | [`ELU.Algebra.TensorProducts.TensorTransfer`](../ELU/Algebra/TensorProducts/TensorTransfer.lean) |
| `ELU.Analysis.WordDifference` | [`ELU.Algebra.TensorProducts.WordDifference`](../ELU/Algebra/TensorProducts/WordDifference.lean) |
| `ELU.Analysis.WordInsertion` | [`ELU.Algebra.TensorProducts.WordInsertion`](../ELU/Algebra/TensorProducts/WordInsertion.lean) |
| `ELU.Analysis.WordInsertionChange` | [`ELU.Algebra.TensorProducts.WordInsertionChange`](../ELU/Algebra/TensorProducts/WordInsertionChange.lean) |
| `ELU.Analysis.WordInteraction` | [`ELU.Algebra.TensorProducts.WordInteraction`](../ELU/Algebra/TensorProducts/WordInteraction.lean) |
| `ELU.Analysis.WordOperator` | [`ELU.Algebra.TensorProducts.WordOperator`](../ELU/Algebra/TensorProducts/WordOperator.lean) |
| `ELU.Analysis.WordPrepend` | [`ELU.Algebra.TensorProducts.WordPrepend`](../ELU/Algebra/TensorProducts/WordPrepend.lean) |
| `ELU.Probability.ArrayCopies` | [`ELU.Algebra.Matrices.ArrayCopies`](../ELU/Algebra/Matrices/ArrayCopies.lean) |
| `ELU.Probability.ArraySpectralPath` | [`ELU.Algebra.Matrices.ArraySpectralPath`](../ELU/Algebra/Matrices/ArraySpectralPath.lean) |
| `ELU.Probability.CenteredCovariance` | [`ELU.Algebra.Projections.CenteredCovariance`](../ELU/Algebra/Projections/CenteredCovariance.lean) |
| `ELU.Probability.CenteredFrobenius` | [`ELU.Algebra.Matrices.CenteredFrobenius`](../ELU/Algebra/Matrices/CenteredFrobenius.lean) |
| `ELU.Probability.CenteredQuadratic` | [`ELU.Algebra.Projections.CenteredQuadratic`](../ELU/Algebra/Projections/CenteredQuadratic.lean) |
| `ELU.Probability.CenteringSupport` | [`ELU.Algebra.Projections.CenteringSupport`](../ELU/Algebra/Projections/CenteringSupport.lean) |
| `ELU.Probability.ColumnContraction` | [`ELU.Algebra.Matrices.ColumnContraction`](../ELU/Algebra/Matrices/ColumnContraction.lean) |
| `ELU.Probability.CovarianceEntries` | [`ELU.Algebra.Matrices.CovarianceEntries`](../ELU/Algebra/Matrices/CovarianceEntries.lean) |
| `ELU.Probability.DirectionNorm` | [`ELU.Algebra.Projections.DirectionNorm`](../ELU/Algebra/Projections/DirectionNorm.lean) |
| `ELU.Probability.FiniteAbsMax` | [`ELU.Algebra.FiniteSums.FiniteAbsMax`](../ELU/Algebra/FiniteSums/FiniteAbsMax.lean) |
| `ELU.Probability.ProjectedCovariance` | [`ELU.Algebra.Projections.ProjectedCovariance`](../ELU/Algebra/Projections/ProjectedCovariance.lean) |
| `ELU.Probability.ProjectionBounds` | [`ELU.Algebra.Projections.ProjectionBounds`](../ELU/Algebra/Projections/ProjectionBounds.lean) |
| `ELU.Probability.ProjectionDirection` | [`ELU.Algebra.Projections.ProjectionDirection`](../ELU/Algebra/Projections/ProjectionDirection.lean) |
| `ELU.Probability.QuadIntegral` | [`ELU.Algebra.FiniteSums.QuadIntegral`](../ELU/Algebra/FiniteSums/QuadIntegral.lean) |
| `ELU.Probability.QuadraticSpectralBounds` | [`ELU.Algebra.Matrices.QuadraticSpectralBounds`](../ELU/Algebra/Matrices/QuadraticSpectralBounds.lean) |
| `ELU.Probability.QuadraticSpectrum` | [`ELU.Algebra.Matrices.QuadraticSpectrum`](../ELU/Algebra/Matrices/QuadraticSpectrum.lean) |
| `ELU.Probability.ResidualCovariance` | [`ELU.Algebra.Projections.ResidualCovariance`](../ELU/Algebra/Projections/ResidualCovariance.lean) |
| `ELU.Probability.ResidualScales` | [`ELU.Algebra.Matrices.ResidualScales`](../ELU/Algebra/Matrices/ResidualScales.lean) |
| `ELU.Probability.SpectralBounds` | [`ELU.Algebra.Matrices.SpectralBounds`](../ELU/Algebra/Matrices/SpectralBounds.lean) |
| `ELU.Probability.SpectralCubic` | [`ELU.Algebra.Projections.SpectralCubic`](../ELU/Algebra/Projections/SpectralCubic.lean) |
| `ELU.Probability.WeightBounds` | [`ELU.Algebra.Matrices.WeightBounds`](../ELU/Algebra/Matrices/WeightBounds.lean) |
| `ELU.Probability.WeightedAffineBound` | [`ELU.Algebra.FiniteSums.WeightedAffineBound`](../ELU/Algebra/FiniteSums/WeightedAffineBound.lean) |

</details>

<details>
<summary>Analysis (46)</summary>

| Earlier import | Current import |
|---|---|
| `ELU.Analysis.DeterminantBounds` | [`ELU.Analysis.Differentiation.DeterminantBounds`](../ELU/Analysis/Differentiation/DeterminantBounds.lean) |
| `ELU.Analysis.DeterminantSlope` | [`ELU.Analysis.Differentiation.DeterminantSlope`](../ELU/Analysis/Differentiation/DeterminantSlope.lean) |
| `ELU.Analysis.EndpointTaylor` | [`ELU.Analysis.Inequalities.EndpointTaylor`](../ELU/Analysis/Inequalities/EndpointTaylor.lean) |
| `ELU.Analysis.FejerKernel` | [`ELU.Analysis.Fourier.FejerKernel`](../ELU/Analysis/Fourier/FejerKernel.lean) |
| `ELU.Analysis.FejerPrimitive` | [`ELU.Analysis.Fourier.FejerPrimitive`](../ELU/Analysis/Fourier/FejerPrimitive.lean) |
| `ELU.Analysis.FourthSeries` | [`ELU.Analysis.Series.FourthSeries`](../ELU/Analysis/Series/FourthSeries.lean) |
| `ELU.Analysis.GeometricGap` | [`ELU.Analysis.Series.GeometricGap`](../ELU/Analysis/Series/GeometricGap.lean) |
| `ELU.Analysis.GeometricMeanExpansion` | [`ELU.Analysis.Inequalities.GeometricMeanExpansion`](../ELU/Analysis/Inequalities/GeometricMeanExpansion.lean) |
| `ELU.Analysis.InverseSquareSlope` | [`ELU.Analysis.Differentiation.InverseSquareSlope`](../ELU/Analysis/Differentiation/InverseSquareSlope.lean) |
| `ELU.Analysis.Lobatto` | [`ELU.Analysis.Interpolation.Lobatto`](../ELU/Analysis/Interpolation/Lobatto.lean) |
| `ELU.Analysis.LobattoMoments` | [`ELU.Analysis.Interpolation.LobattoMoments`](../ELU/Analysis/Interpolation/LobattoMoments.lean) |
| `ELU.Analysis.LogQuadratic` | [`ELU.Analysis.Inequalities.LogQuadratic`](../ELU/Analysis/Inequalities/LogQuadratic.lean) |
| `ELU.Analysis.LogSquareBound` | [`ELU.Analysis.Inequalities.LogSquareBound`](../ELU/Analysis/Inequalities/LogSquareBound.lean) |
| `ELU.Analysis.LogVarianceGap` | [`ELU.Analysis.Inequalities.LogVarianceGap`](../ELU/Analysis/Inequalities/LogVarianceGap.lean) |
| `ELU.Analysis.MomentSeries` | [`ELU.Analysis.Series.MomentSeries`](../ELU/Analysis/Series/MomentSeries.lean) |
| `ELU.Analysis.ProductComparison` | [`ELU.Analysis.Inequalities.ProductComparison`](../ELU/Analysis/Inequalities/ProductComparison.lean) |
| `ELU.Analysis.QuadraticDerivative` | [`ELU.Analysis.Differentiation.QuadraticDerivative`](../ELU/Analysis/Differentiation/QuadraticDerivative.lean) |
| `ELU.Analysis.SegmentChange` | [`ELU.Analysis.Differentiation.SegmentChange`](../ELU/Analysis/Differentiation/SegmentChange.lean) |
| `ELU.Analysis.ShiftedMomentSeries` | [`ELU.Analysis.Series.ShiftedMomentSeries`](../ELU/Analysis/Series/ShiftedMomentSeries.lean) |
| `ELU.Probability.CharacteristicSine` | [`ELU.Analysis.Fourier.CharacteristicSine`](../ELU/Analysis/Fourier/CharacteristicSine.lean) |
| `ELU.Probability.CharacteristicTaylor` | [`ELU.Analysis.Fourier.CharacteristicTaylor`](../ELU/Analysis/Fourier/CharacteristicTaylor.lean) |
| `ELU.Probability.CosineRectangle` | [`ELU.Analysis.Fourier.CosineRectangle`](../ELU/Analysis/Fourier/CosineRectangle.lean) |
| `ELU.Probability.ExponentialTiltDerivative` | [`ELU.Analysis.Differentiation.ExponentialTiltDerivative`](../ELU/Analysis/Differentiation/ExponentialTiltDerivative.lean) |
| `ELU.Probability.FejerBox` | [`ELU.Analysis.Fourier.FejerBox`](../ELU/Analysis/Fourier/FejerBox.lean) |
| `ELU.Probability.FejerCellTransform` | [`ELU.Analysis.Fourier.FejerCellTransform`](../ELU/Analysis/Fourier/FejerCellTransform.lean) |
| `ELU.Probability.FejerComparison` | [`ELU.Analysis.Fourier.FejerComparison`](../ELU/Analysis/Fourier/FejerComparison.lean) |
| `ELU.Probability.FejerFrequency` | [`ELU.Analysis.Fourier.FejerFrequency`](../ELU/Analysis/Fourier/FejerFrequency.lean) |
| `ELU.Probability.FejerLaw` | [`ELU.Analysis.Fourier.FejerLaw`](../ELU/Analysis/Fourier/FejerLaw.lean) |
| `ELU.Probability.FejerSmoothing` | [`ELU.Analysis.Fourier.FejerSmoothing`](../ELU/Analysis/Fourier/FejerSmoothing.lean) |
| `ELU.Probability.FourierSmoothing` | [`ELU.Analysis.Fourier.FourierSmoothing`](../ELU/Analysis/Fourier/FourierSmoothing.lean) |
| `ELU.Probability.MatchedMoments` | [`ELU.Analysis.Interpolation.MatchedMoments`](../ELU/Analysis/Interpolation/MatchedMoments.lean) |
| `ELU.Probability.MatchedSeparation` | [`ELU.Analysis.Interpolation.MatchedSeparation`](../ELU/Analysis/Interpolation/MatchedSeparation.lean) |
| `ELU.Probability.MatchedSeries` | [`ELU.Analysis.Series.MatchedSeries`](../ELU/Analysis/Series/MatchedSeries.lean) |
| `ELU.Probability.MixedLaplaceSeries` | [`ELU.Analysis.Series.MixedLaplaceSeries`](../ELU/Analysis/Series/MixedLaplaceSeries.lean) |
| `ELU.Probability.NonnegativeSeries` | [`ELU.Analysis.Series.NonnegativeSeries`](../ELU/Analysis/Series/NonnegativeSeries.lean) |
| `ELU.Probability.ParameterPerturbation` | [`ELU.Analysis.Inequalities.ParameterPerturbation`](../ELU/Analysis/Inequalities/ParameterPerturbation.lean) |
| `ELU.Probability.PowerMomentDerivative` | [`ELU.Analysis.Differentiation.PowerMomentDerivative`](../ELU/Analysis/Differentiation/PowerMomentDerivative.lean) |
| `ELU.Probability.RectangleTest` | [`ELU.Analysis.Fourier.RectangleTest`](../ELU/Analysis/Fourier/RectangleTest.lean) |
| `ELU.Probability.ScoreRule` | [`ELU.Analysis.Differentiation.ScoreRule`](../ELU/Analysis/Differentiation/ScoreRule.lean) |
| `ELU.Probability.SignedWeights` | [`ELU.Analysis.Interpolation.SignedWeights`](../ELU/Analysis/Interpolation/SignedWeights.lean) |
| `ELU.Probability.WeightedExponential` | [`ELU.Analysis.Series.WeightedExponential`](../ELU/Analysis/Series/WeightedExponential.lean) |
| `ELU.Probability.WeightedExponentialFourth` | [`ELU.Analysis.Series.WeightedExponentialFourth`](../ELU/Analysis/Series/WeightedExponentialFourth.lean) |
| `ELU.Probability.WeightedLocalBound` | [`ELU.Analysis.Series.WeightedLocalBound`](../ELU/Analysis/Series/WeightedLocalBound.lean) |
| `ELU.Probability.WeightedLocalNorm` | [`ELU.Analysis.Series.WeightedLocalNorm`](../ELU/Analysis/Series/WeightedLocalNorm.lean) |
| `ELU.Probability.WeightedRemainder` | [`ELU.Analysis.Inequalities.WeightedRemainder`](../ELU/Analysis/Inequalities/WeightedRemainder.lean) |
| `ELU.Probability.WeightedShiftedExp` | [`ELU.Analysis.Series.WeightedShiftedExp`](../ELU/Analysis/Series/WeightedShiftedExp.lean) |

</details>

<details>
<summary>Asymptotics (32)</summary>

| Earlier import | Current import |
|---|---|
| `ELU.Analysis.ComparableLog` | [`ELU.Asymptotics.Rates.ComparableLog`](../ELU/Asymptotics/Rates/ComparableLog.lean) |
| `ELU.Analysis.GaussianEnvelope` | [`ELU.Asymptotics.NormalApproximation.GaussianEnvelope`](../ELU/Asymptotics/NormalApproximation/GaussianEnvelope.lean) |
| `ELU.Analysis.LogInverseComparison` | [`ELU.Asymptotics.Rates.LogInverseComparison`](../ELU/Asymptotics/Rates/LogInverseComparison.lean) |
| `ELU.Analysis.LogarithmicOrder` | [`ELU.Asymptotics.Rates.LogarithmicOrder`](../ELU/Asymptotics/Rates/LogarithmicOrder.lean) |
| `ELU.Analysis.ProductScale` | [`ELU.Asymptotics.Rates.ProductScale`](../ELU/Asymptotics/Rates/ProductScale.lean) |
| `ELU.Probability.CharacteristicComparison` | [`ELU.Asymptotics.NormalApproximation.CharacteristicComparison`](../ELU/Asymptotics/NormalApproximation/CharacteristicComparison.lean) |
| `ELU.Probability.CharacteristicEnvelope` | [`ELU.Asymptotics.NormalApproximation.CharacteristicEnvelope`](../ELU/Asymptotics/NormalApproximation/CharacteristicEnvelope.lean) |
| `ELU.Probability.ConditionalLogRate` | [`ELU.Asymptotics.ModerateDeviations.ConditionalLogRate`](../ELU/Asymptotics/ModerateDeviations/ConditionalLogRate.lean) |
| `ELU.Probability.CubicCgf` | [`ELU.Asymptotics.ModerateDeviations.CubicCgf`](../ELU/Asymptotics/ModerateDeviations/CubicCgf.lean) |
| `ELU.Probability.CubicSmoothing` | [`ELU.Asymptotics.NormalApproximation.CubicSmoothing`](../ELU/Asymptotics/NormalApproximation/CubicSmoothing.lean) |
| `ELU.Probability.EventBound` | [`ELU.Asymptotics.StochasticOrder.EventBound`](../ELU/Asymptotics/StochasticOrder/EventBound.lean) |
| `ELU.Probability.ExponentialTilt` | [`ELU.Asymptotics.ModerateDeviations.ExponentialTilt`](../ELU/Asymptotics/ModerateDeviations/ExponentialTilt.lean) |
| `ELU.Probability.GaussianLogThreshold` | [`ELU.Asymptotics.Rates.GaussianLogThreshold`](../ELU/Asymptotics/Rates/GaussianLogThreshold.lean) |
| `ELU.Probability.GaussianMiss` | [`ELU.Asymptotics.Rates.GaussianMiss`](../ELU/Asymptotics/Rates/GaussianMiss.lean) |
| `ELU.Probability.GaussianProductModerate` | [`ELU.Asymptotics.ModerateDeviations.GaussianProductModerate`](../ELU/Asymptotics/ModerateDeviations/GaussianProductModerate.lean) |
| `ELU.Probability.LogRate` | [`ELU.Asymptotics.ModerateDeviations.LogRate`](../ELU/Asymptotics/ModerateDeviations/LogRate.lean) |
| `ELU.Probability.LogTailInversion` | [`ELU.Asymptotics.ModerateDeviations.LogTailInversion`](../ELU/Asymptotics/ModerateDeviations/LogTailInversion.lean) |
| `ELU.Probability.ModerateAbsolute` | [`ELU.Asymptotics.ModerateDeviations.ModerateAbsolute`](../ELU/Asymptotics/ModerateDeviations/ModerateAbsolute.lean) |
| `ELU.Probability.ModerateCgf` | [`ELU.Asymptotics.ModerateDeviations.ModerateCgf`](../ELU/Asymptotics/ModerateDeviations/ModerateCgf.lean) |
| `ELU.Probability.ModerateLevel` | [`ELU.Asymptotics.ModerateDeviations.ModerateLevel`](../ELU/Asymptotics/ModerateDeviations/ModerateLevel.lean) |
| `ELU.Probability.ModerateTails` | [`ELU.Asymptotics.ModerateDeviations.ModerateTails`](../ELU/Asymptotics/ModerateDeviations/ModerateTails.lean) |
| `ELU.Probability.NoiseTail` | [`ELU.Asymptotics.NormalApproximation.NoiseTail`](../ELU/Asymptotics/NormalApproximation/NoiseTail.lean) |
| `ELU.Probability.NullGramCDF` | [`ELU.Asymptotics.NormalApproximation.NullGramCDF`](../ELU/Asymptotics/NormalApproximation/NullGramCDF.lean) |
| `ELU.Probability.ProbabilityFilter` | [`ELU.Asymptotics.StochasticOrder.ProbabilityFilter`](../ELU/Asymptotics/StochasticOrder/ProbabilityFilter.lean) |
| `ELU.Probability.ProbabilityLog` | [`ELU.Asymptotics.StochasticOrder.ProbabilityLog`](../ELU/Asymptotics/StochasticOrder/ProbabilityLog.lean) |
| `ELU.Probability.ProbabilityPullback` | [`ELU.Asymptotics.StochasticOrder.ProbabilityPullback`](../ELU/Asymptotics/StochasticOrder/ProbabilityPullback.lean) |
| `ELU.Probability.ScaledCgf` | [`ELU.Asymptotics.ModerateDeviations.ScaledCgf`](../ELU/Asymptotics/ModerateDeviations/ScaledCgf.lean) |
| `ELU.Probability.SectionBounds` | [`ELU.Asymptotics.ModerateDeviations.SectionBounds`](../ELU/Asymptotics/ModerateDeviations/SectionBounds.lean) |
| `ELU.Probability.StochasticMoment` | [`ELU.Asymptotics.StochasticOrder.StochasticMoment`](../ELU/Asymptotics/StochasticOrder/StochasticMoment.lean) |
| `ELU.Probability.StochasticOrder` | [`ELU.Asymptotics.StochasticOrder.StochasticOrder`](../ELU/Asymptotics/StochasticOrder/StochasticOrder.lean) |
| `ELU.Probability.WeightedBerryEsseen` | [`ELU.Asymptotics.NormalApproximation.WeightedBerryEsseen`](../ELU/Asymptotics/NormalApproximation/WeightedBerryEsseen.lean) |
| `ELU.Probability.WeightedGramModerate` | [`ELU.Asymptotics.ModerateDeviations.WeightedGramModerate`](../ELU/Asymptotics/ModerateDeviations/WeightedGramModerate.lean) |

</details>

<details>
<summary>Probability (209)</summary>

| Earlier import | Current import |
|---|---|
| `ELU.Algebra.BlockWhitening` | [`ELU.Probability.Gaussian.Comparison.BlockWhitening`](../ELU/Probability/Gaussian/Comparison/BlockWhitening.lean) |
| `ELU.Algebra.CovarianceSplit` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.CovarianceSplit`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/CovarianceSplit.lean) |
| `ELU.Algebra.CrossEntries` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.CrossEntries`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/CrossEntries.lean) |
| `ELU.Algebra.PairedCovariance` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedCovariance`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/PairedCovariance.lean) |
| `ELU.Algebra.PairedLower` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedLower`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/PairedLower.lean) |
| `ELU.Algebra.PrincipalPerturbation` | [`ELU.Probability.Gaussian.Comparison.PrincipalPerturbation`](../ELU/Probability/Gaussian/Comparison/PrincipalPerturbation.lean) |
| `ELU.Algebra.QuadraticDeterminant` | [`ELU.Probability.Gaussian.CharacteristicFunctions.QuadraticDeterminant`](../ELU/Probability/Gaussian/CharacteristicFunctions/QuadraticDeterminant.lean) |
| `ELU.Algebra.RelativeCovariance` | [`ELU.Probability.Gaussian.Likelihood.RelativeCovariance`](../ELU/Probability/Gaussian/Likelihood/RelativeCovariance.lean) |
| `ELU.Algebra.SpectralLower` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.SpectralLower`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/SpectralLower.lean) |
| `ELU.Algebra.SwapCoordinate` | [`ELU.Probability.Resampling.SwapCoordinate`](../ELU/Probability/Resampling/SwapCoordinate.lean) |
| `ELU.Algebra.WickTrace` | [`ELU.Probability.Gaussian.QuadraticForms.WickTrace`](../ELU/Probability/Gaussian/QuadraticForms/WickTrace.lean) |
| `ELU.Analysis.DominatedL2` | [`ELU.Probability.Gaussian.Chaos.DominatedL2`](../ELU/Probability/Gaussian/Chaos/DominatedL2.lean) |
| `ELU.Analysis.GramIsometry` | [`ELU.Probability.Gaussian.Chaos.GramIsometry`](../ELU/Probability/Gaussian/Chaos/GramIsometry.lean) |
| `ELU.Analysis.PencilSlopeBound` | [`ELU.Probability.Gaussian.CharacteristicFunctions.PencilSlopeBound`](../ELU/Probability/Gaussian/CharacteristicFunctions/PencilSlopeBound.lean) |
| `ELU.Analysis.QuadraticPencil` | [`ELU.Probability.Gaussian.CharacteristicFunctions.QuadraticPencil`](../ELU/Probability/Gaussian/CharacteristicFunctions/QuadraticPencil.lean) |
| `ELU.Analysis.TotalSeries` | [`ELU.Probability.Gaussian.Chaos.TotalSeries`](../ELU/Probability/Gaussian/Chaos/TotalSeries.lean) |
| `ELU.Analysis.VarianceIncrease` | [`ELU.Probability.Gaussian.Likelihood.VarianceIncrease`](../ELU/Probability/Gaussian/Likelihood/VarianceIncrease.lean) |
| `ELU.Probability.AffineProductMoment` | [`ELU.Probability.Moments.AffineProductMoment`](../ELU/Probability/Moments/AffineProductMoment.lean) |
| `ELU.Probability.AllMoments` | [`ELU.Probability.Moments.AllMoments`](../ELU/Probability/Moments/AllMoments.lean) |
| `ELU.Probability.ArrayCharacteristic` | [`ELU.Probability.Gaussian.CharacteristicFunctions.ArrayCharacteristic`](../ELU/Probability/Gaussian/CharacteristicFunctions/ArrayCharacteristic.lean) |
| `ELU.Probability.ArrayEndpoints` | [`ELU.Probability.Gaussian.Perturbation.Derivatives.ArrayEndpoints`](../ELU/Probability/Gaussian/Perturbation/Derivatives/ArrayEndpoints.lean) |
| `ELU.Probability.ArrayLinear` | [`ELU.Probability.Gaussian.Perturbation.Derivatives.ArrayLinear`](../ELU/Probability/Gaussian/Perturbation/Derivatives/ArrayLinear.lean) |
| `ELU.Probability.ArrayNoise` | [`ELU.Probability.Gaussian.Perturbation.Smoothing.ArrayNoise`](../ELU/Probability/Gaussian/Perturbation/Smoothing/ArrayNoise.lean) |
| `ELU.Probability.ArrayProducts` | [`ELU.Probability.Conditional.ArrayProducts`](../ELU/Probability/Conditional/ArrayProducts.lean) |
| `ELU.Probability.ArrayScore` | [`ELU.Probability.Gaussian.Perturbation.Derivatives.ArrayScore`](../ELU/Probability/Gaussian/Perturbation/Derivatives/ArrayScore.lean) |
| `ELU.Probability.ArraySlopeBound` | [`ELU.Probability.Gaussian.CharacteristicFunctions.ArraySlopeBound`](../ELU/Probability/Gaussian/CharacteristicFunctions/ArraySlopeBound.lean) |
| `ELU.Probability.ArrayTaylor` | [`ELU.Probability.Gaussian.Perturbation.Derivatives.ArrayTaylor`](../ELU/Probability/Gaussian/Perturbation/Derivatives/ArrayTaylor.lean) |
| `ELU.Probability.ArrayTransformDecay` | [`ELU.Probability.Gaussian.CharacteristicFunctions.ArrayTransformDecay`](../ELU/Probability/Gaussian/CharacteristicFunctions/ArrayTransformDecay.lean) |
| `ELU.Probability.ArrayTransformTaylor` | [`ELU.Probability.Gaussian.CharacteristicFunctions.ArrayTransformTaylor`](../ELU/Probability/Gaussian/CharacteristicFunctions/ArrayTransformTaylor.lean) |
| `ELU.Probability.Atomless` | [`ELU.Probability.Distributions.Atomless`](../ELU/Probability/Distributions/Atomless.lean) |
| `ELU.Probability.BlockClipping` | [`ELU.Probability.Moments.BlockClipping`](../ELU/Probability/Moments/BlockClipping.lean) |
| `ELU.Probability.BlockMoments` | [`ELU.Probability.Moments.BlockMoments`](../ELU/Probability/Moments/BlockMoments.lean) |
| `ELU.Probability.CanonicalArray` | [`ELU.Probability.Gaussian.Perturbation.Smoothing.CanonicalArray`](../ELU/Probability/Gaussian/Perturbation/Smoothing/CanonicalArray.lean) |
| `ELU.Probability.CdfStandardization` | [`ELU.Probability.Distributions.CdfStandardization`](../ELU/Probability/Distributions/CdfStandardization.lean) |
| `ELU.Probability.CdfTail` | [`ELU.Probability.Distributions.CdfTail`](../ELU/Probability/Distributions/CdfTail.lean) |
| `ELU.Probability.ConditionalCrossing` | [`ELU.Probability.Conditional.ConditionalCrossing`](../ELU/Probability/Conditional/ConditionalCrossing.lean) |
| `ELU.Probability.ConditionalDifference` | [`ELU.Probability.Conditional.ConditionalDifference`](../ELU/Probability/Conditional/ConditionalDifference.lean) |
| `ELU.Probability.ConditionalEventCovariance` | [`ELU.Probability.Conditional.ConditionalEventCovariance`](../ELU/Probability/Conditional/ConditionalEventCovariance.lean) |
| `ELU.Probability.ConditionalGaussianBand` | [`ELU.Probability.Gaussian.Concentration.ConditionalGaussianBand`](../ELU/Probability/Gaussian/Concentration/ConditionalGaussianBand.lean) |
| `ELU.Probability.ConditionalPairVariance` | [`ELU.Probability.Conditional.ConditionalPairVariance`](../ELU/Probability/Conditional/ConditionalPairVariance.lean) |
| `ELU.Probability.ConstantComparison` | [`ELU.Probability.Gaussian.Arrays.ConstantComparison`](../ELU/Probability/Gaussian/Arrays/ConstantComparison.lean) |
| `ELU.Probability.ConstantNoise` | [`ELU.Probability.Gaussian.Arrays.ConstantNoise`](../ELU/Probability/Gaussian/Arrays/ConstantNoise.lean) |
| `ELU.Probability.CrossChange` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.CrossChange`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/CrossChange.lean) |
| `ELU.Probability.CrossEstimates` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.CrossEstimates`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/CrossEstimates.lean) |
| `ELU.Probability.CrossGramTail` | [`ELU.Probability.Gaussian.GramMatrices.Tails.CrossGramTail`](../ELU/Probability/Gaussian/GramMatrices/Tails/CrossGramTail.lean) |
| `ELU.Probability.DiagonalBounds` | [`ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalBounds`](../ELU/Probability/Gaussian/Perturbation/Derivatives/DiagonalBounds.lean) |
| `ELU.Probability.DiagonalChi` | [`ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalChi`](../ELU/Probability/Gaussian/Perturbation/Derivatives/DiagonalChi.lean) |
| `ELU.Probability.DiagonalCovariance` | [`ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalCovariance`](../ELU/Probability/Gaussian/Perturbation/Derivatives/DiagonalCovariance.lean) |
| `ELU.Probability.DiagonalDerivative` | [`ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalDerivative`](../ELU/Probability/Gaussian/Perturbation/Derivatives/DiagonalDerivative.lean) |
| `ELU.Probability.DiagonalEndpoints` | [`ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalEndpoints`](../ELU/Probability/Gaussian/Perturbation/Derivatives/DiagonalEndpoints.lean) |
| `ELU.Probability.DiagonalEnvelope` | [`ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalEnvelope`](../ELU/Probability/Gaussian/Perturbation/Derivatives/DiagonalEnvelope.lean) |
| `ELU.Probability.DiagonalEvent` | [`ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalEvent`](../ELU/Probability/Gaussian/Perturbation/Derivatives/DiagonalEvent.lean) |
| `ELU.Probability.DiagonalGaussian` | [`ELU.Probability.Gaussian.Likelihood.DiagonalGaussian`](../ELU/Probability/Gaussian/Likelihood/DiagonalGaussian.lean) |
| `ELU.Probability.DiagonalScale` | [`ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalScale`](../ELU/Probability/Gaussian/Perturbation/Derivatives/DiagonalScale.lean) |
| `ELU.Probability.DiagonalScore` | [`ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalScore`](../ELU/Probability/Gaussian/Perturbation/Derivatives/DiagonalScore.lean) |
| `ELU.Probability.DirectionMomentBound` | [`ELU.Probability.Gaussian.Moments.DirectionMomentBound`](../ELU/Probability/Gaussian/Moments/DirectionMomentBound.lean) |
| `ELU.Probability.DispersionShortfall` | [`ELU.Probability.Gaussian.QuadraticForms.DispersionShortfall`](../ELU/Probability/Gaussian/QuadraticForms/DispersionShortfall.lean) |
| `ELU.Probability.EntropyTest` | [`ELU.Probability.Distributions.EntropyTest`](../ELU/Probability/Distributions/EntropyTest.lean) |
| `ELU.Probability.EventCovariance` | [`ELU.Probability.Conditional.EventCovariance`](../ELU/Probability/Conditional/EventCovariance.lean) |
| `ELU.Probability.EventCovarianceDistance` | [`ELU.Probability.Distributions.EventCovarianceDistance`](../ELU/Probability/Distributions/EventCovarianceDistance.lean) |
| `ELU.Probability.EventCovarianceRange` | [`ELU.Probability.Distributions.EventCovarianceRange`](../ELU/Probability/Distributions/EventCovarianceRange.lean) |
| `ELU.Probability.EventDifference` | [`ELU.Probability.Conditional.EventDifference`](../ELU/Probability/Conditional/EventDifference.lean) |
| `ELU.Probability.ExponentialTotal` | [`ELU.Probability.Gaussian.Chaos.ExponentialTotal`](../ELU/Probability/Gaussian/Chaos/ExponentialTotal.lean) |
| `ELU.Probability.FiniteChoice` | [`ELU.Probability.Conditional.FiniteChoice`](../ELU/Probability/Conditional/FiniteChoice.lean) |
| `ELU.Probability.FiniteMixture` | [`ELU.Probability.Distributions.FiniteMixture`](../ELU/Probability/Distributions/FiniteMixture.lean) |
| `ELU.Probability.FlatArrayLaw` | [`ELU.Probability.Gaussian.Arrays.FlatArrayLaw`](../ELU/Probability/Gaussian/Arrays/FlatArrayLaw.lean) |
| `ELU.Probability.FunctionalDifference` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.FunctionalDifference`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/FunctionalDifference.lean) |
| `ELU.Probability.FunctionalTransfer` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.FunctionalTransfer`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/FunctionalTransfer.lean) |
| `ELU.Probability.FunctionalVariation` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.FunctionalVariation`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/FunctionalVariation.lean) |
| `ELU.Probability.GaussianArray` | [`ELU.Probability.Gaussian.Arrays.GaussianArray`](../ELU/Probability/Gaussian/Arrays/GaussianArray.lean) |
| `ELU.Probability.GaussianArrayComparison` | [`ELU.Probability.Gaussian.Comparison.GaussianArrayComparison`](../ELU/Probability/Gaussian/Comparison/GaussianArrayComparison.lean) |
| `ELU.Probability.GaussianArrayLaw` | [`ELU.Probability.Gaussian.Arrays.GaussianArrayLaw`](../ELU/Probability/Gaussian/Arrays/GaussianArrayLaw.lean) |
| `ELU.Probability.GaussianArrayParameter` | [`ELU.Probability.Gaussian.Arrays.GaussianArrayParameter`](../ELU/Probability/Gaussian/Arrays/GaussianArrayParameter.lean) |
| `ELU.Probability.GaussianAtomless` | [`ELU.Probability.Gaussian.Arrays.GaussianAtomless`](../ELU/Probability/Gaussian/Arrays/GaussianAtomless.lean) |
| `ELU.Probability.GaussianBand` | [`ELU.Probability.Gaussian.Concentration.GaussianBand`](../ELU/Probability/Gaussian/Concentration/GaussianBand.lean) |
| `ELU.Probability.GaussianBlockComparison` | [`ELU.Probability.Gaussian.Comparison.GaussianBlockComparison`](../ELU/Probability/Gaussian/Comparison/GaussianBlockComparison.lean) |
| `ELU.Probability.GaussianBlocks` | [`ELU.Probability.Gaussian.Arrays.GaussianBlocks`](../ELU/Probability/Gaussian/Arrays/GaussianBlocks.lean) |
| `ELU.Probability.GaussianCentering` | [`ELU.Probability.Gaussian.Arrays.GaussianCentering`](../ELU/Probability/Gaussian/Arrays/GaussianCentering.lean) |
| `ELU.Probability.GaussianChiControl` | [`ELU.Probability.Gaussian.Concentration.GaussianChiControl`](../ELU/Probability/Gaussian/Concentration/GaussianChiControl.lean) |
| `ELU.Probability.GaussianCoefficients` | [`ELU.Probability.Gaussian.Chaos.GaussianCoefficients`](../ELU/Probability/Gaussian/Chaos/GaussianCoefficients.lean) |
| `ELU.Probability.GaussianContrasts` | [`ELU.Probability.Gaussian.Arrays.GaussianContrasts`](../ELU/Probability/Gaussian/Arrays/GaussianContrasts.lean) |
| `ELU.Probability.GaussianCoordinateTail` | [`ELU.Probability.Gaussian.Concentration.GaussianCoordinateTail`](../ELU/Probability/Gaussian/Concentration/GaussianCoordinateTail.lean) |
| `ELU.Probability.GaussianCopies` | [`ELU.Probability.Gaussian.Arrays.GaussianCopies`](../ELU/Probability/Gaussian/Arrays/GaussianCopies.lean) |
| `ELU.Probability.GaussianEventTransfer` | [`ELU.Probability.Gaussian.Comparison.GaussianEventTransfer`](../ELU/Probability/Gaussian/Comparison/GaussianEventTransfer.lean) |
| `ELU.Probability.GaussianEventVector` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.GaussianEventVector`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/GaussianEventVector.lean) |
| `ELU.Probability.GaussianFourthSum` | [`ELU.Probability.Gaussian.Moments.GaussianFourthSum`](../ELU/Probability/Gaussian/Moments/GaussianFourthSum.lean) |
| `ELU.Probability.GaussianFunctional` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.GaussianFunctional`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/GaussianFunctional.lean) |
| `ELU.Probability.GaussianGram` | [`ELU.Probability.Gaussian.Arrays.GaussianGram`](../ELU/Probability/Gaussian/Arrays/GaussianGram.lean) |
| `ELU.Probability.GaussianGramApproximation` | [`ELU.Probability.Gaussian.GramMatrices.Comparison.GaussianGramApproximation`](../ELU/Probability/Gaussian/GramMatrices/Comparison/GaussianGramApproximation.lean) |
| `ELU.Probability.GaussianGramDifference` | [`ELU.Probability.Gaussian.GramMatrices.Comparison.GaussianGramDifference`](../ELU/Probability/Gaussian/GramMatrices/Comparison/GaussianGramDifference.lean) |
| `ELU.Probability.GaussianGramLaw` | [`ELU.Probability.Gaussian.GramMatrices.GaussianGramLaw`](../ELU/Probability/Gaussian/GramMatrices/GaussianGramLaw.lean) |
| `ELU.Probability.GaussianGramPerturbation` | [`ELU.Probability.Gaussian.GramMatrices.Comparison.GaussianGramPerturbation`](../ELU/Probability/Gaussian/GramMatrices/Comparison/GaussianGramPerturbation.lean) |
| `ELU.Probability.GaussianGramRate` | [`ELU.Probability.Gaussian.GramMatrices.Tails.GaussianGramRate`](../ELU/Probability/Gaussian/GramMatrices/Tails/GaussianGramRate.lean) |
| `ELU.Probability.GaussianGramRotation` | [`ELU.Probability.Gaussian.GramMatrices.Comparison.GaussianGramRotation`](../ELU/Probability/Gaussian/GramMatrices/Comparison/GaussianGramRotation.lean) |
| `ELU.Probability.GaussianGramScale` | [`ELU.Probability.Gaussian.GramMatrices.Comparison.GaussianGramScale`](../ELU/Probability/Gaussian/GramMatrices/Comparison/GaussianGramScale.lean) |
| `ELU.Probability.GaussianGramTail` | [`ELU.Probability.Gaussian.GramMatrices.Tails.GaussianGramTail`](../ELU/Probability/Gaussian/GramMatrices/Tails/GaussianGramTail.lean) |
| `ELU.Probability.GaussianInnerProduct` | [`ELU.Probability.Gaussian.Concentration.GaussianInnerProduct`](../ELU/Probability/Gaussian/Concentration/GaussianInnerProduct.lean) |
| `ELU.Probability.GaussianLocationScale` | [`ELU.Probability.Gaussian.Arrays.GaussianLocationScale`](../ELU/Probability/Gaussian/Arrays/GaussianLocationScale.lean) |
| `ELU.Probability.GaussianMoments` | [`ELU.Probability.Gaussian.Moments.GaussianMoments`](../ELU/Probability/Gaussian/Moments/GaussianMoments.lean) |
| `ELU.Probability.GaussianNormTail` | [`ELU.Probability.Gaussian.Concentration.GaussianNormTail`](../ELU/Probability/Gaussian/Concentration/GaussianNormTail.lean) |
| `ELU.Probability.GaussianPair` | [`ELU.Probability.Gaussian.Arrays.GaussianPair`](../ELU/Probability/Gaussian/Arrays/GaussianPair.lean) |
| `ELU.Probability.GaussianPairMoments` | [`ELU.Probability.Gaussian.Moments.GaussianPairMoments`](../ELU/Probability/Gaussian/Moments/GaussianPairMoments.lean) |
| `ELU.Probability.GaussianPairProduct` | [`ELU.Probability.Gaussian.Arrays.GaussianPairProduct`](../ELU/Probability/Gaussian/Arrays/GaussianPairProduct.lean) |
| `ELU.Probability.GaussianPairRotation` | [`ELU.Probability.Gaussian.GramMatrices.Comparison.GaussianPairRotation`](../ELU/Probability/Gaussian/GramMatrices/Comparison/GaussianPairRotation.lean) |
| `ELU.Probability.GaussianPrincipalLaw` | [`ELU.Probability.Gaussian.Arrays.GaussianPrincipalLaw`](../ELU/Probability/Gaussian/Arrays/GaussianPrincipalLaw.lean) |
| `ELU.Probability.GaussianProduct` | [`ELU.Probability.Gaussian.Arrays.GaussianProduct`](../ELU/Probability/Gaussian/Arrays/GaussianProduct.lean) |
| `ELU.Probability.GaussianProductExpansion` | [`ELU.Probability.Gaussian.Moments.GaussianProductExpansion`](../ELU/Probability/Gaussian/Moments/GaussianProductExpansion.lean) |
| `ELU.Probability.GaussianProductFourth` | [`ELU.Probability.Gaussian.Moments.GaussianProductFourth`](../ELU/Probability/Gaussian/Moments/GaussianProductFourth.lean) |
| `ELU.Probability.GaussianProductMGF` | [`ELU.Probability.Gaussian.Moments.GaussianProductMGF`](../ELU/Probability/Gaussian/Moments/GaussianProductMGF.lean) |
| `ELU.Probability.GaussianProductNorm` | [`ELU.Probability.Gaussian.Moments.GaussianProductNorm`](../ELU/Probability/Gaussian/Moments/GaussianProductNorm.lean) |
| `ELU.Probability.GaussianProductThird` | [`ELU.Probability.Gaussian.Moments.GaussianProductThird`](../ELU/Probability/Gaussian/Moments/GaussianProductThird.lean) |
| `ELU.Probability.GaussianQuadratic` | [`ELU.Probability.Gaussian.QuadraticForms.GaussianQuadratic`](../ELU/Probability/Gaussian/QuadraticForms/GaussianQuadratic.lean) |
| `ELU.Probability.GaussianQuadraticFourth` | [`ELU.Probability.Gaussian.QuadraticForms.GaussianQuadraticFourth`](../ELU/Probability/Gaussian/QuadraticForms/GaussianQuadraticFourth.lean) |
| `ELU.Probability.GaussianRelativeInterval` | [`ELU.Probability.Gaussian.GramMatrices.Tails.GaussianRelativeInterval`](../ELU/Probability/Gaussian/GramMatrices/Tails/GaussianRelativeInterval.lean) |
| `ELU.Probability.GaussianRotation` | [`ELU.Probability.Gaussian.Arrays.GaussianRotation`](../ELU/Probability/Gaussian/Arrays/GaussianRotation.lean) |
| `ELU.Probability.GaussianRowCoupling` | [`ELU.Probability.Gaussian.Comparison.GaussianRowCoupling`](../ELU/Probability/Gaussian/Comparison/GaussianRowCoupling.lean) |
| `ELU.Probability.GaussianRowEvents` | [`ELU.Probability.Gaussian.Comparison.GaussianRowEvents`](../ELU/Probability/Gaussian/Comparison/GaussianRowEvents.lean) |
| `ELU.Probability.GaussianSquareFourth` | [`ELU.Probability.Gaussian.QuadraticForms.GaussianSquareFourth`](../ELU/Probability/Gaussian/QuadraticForms/GaussianSquareFourth.lean) |
| `ELU.Probability.GaussianSquareTail` | [`ELU.Probability.Gaussian.Concentration.GaussianSquareTail`](../ELU/Probability/Gaussian/Concentration/GaussianSquareTail.lean) |
| `ELU.Probability.GaussianVarianceDensity` | [`ELU.Probability.Gaussian.Likelihood.GaussianVarianceDensity`](../ELU/Probability/Gaussian/Likelihood/GaussianVarianceDensity.lean) |
| `ELU.Probability.GaussianVarianceMGF` | [`ELU.Probability.Gaussian.Likelihood.GaussianVarianceMGF`](../ELU/Probability/Gaussian/Likelihood/GaussianVarianceMGF.lean) |
| `ELU.Probability.GaussianVarianceSample` | [`ELU.Probability.Gaussian.Likelihood.GaussianVarianceSample`](../ELU/Probability/Gaussian/Likelihood/GaussianVarianceSample.lean) |
| `ELU.Probability.GaussianVector` | [`ELU.Probability.Gaussian.Arrays.GaussianVector`](../ELU/Probability/Gaussian/Arrays/GaussianVector.lean) |
| `ELU.Probability.GoodEventComparison` | [`ELU.Probability.Gaussian.GramMatrices.Comparison.GoodEventComparison`](../ELU/Probability/Gaussian/GramMatrices/Comparison/GoodEventComparison.lean) |
| `ELU.Probability.GramBand` | [`ELU.Probability.Gaussian.GramMatrices.Tails.GramBand`](../ELU/Probability/Gaussian/GramMatrices/Tails/GramBand.lean) |
| `ELU.Probability.GramBlockMarginals` | [`ELU.Probability.Gaussian.GramMatrices.GramBlockMarginals`](../ELU/Probability/Gaussian/GramMatrices/GramBlockMarginals.lean) |
| `ELU.Probability.GramCenterBound` | [`ELU.Probability.Gaussian.GramMatrices.GramCenterBound`](../ELU/Probability/Gaussian/GramMatrices/GramCenterBound.lean) |
| `ELU.Probability.GramCongruence` | [`ELU.Probability.Gaussian.GramMatrices.GramCongruence`](../ELU/Probability/Gaussian/GramMatrices/GramCongruence.lean) |
| `ELU.Probability.GramCovarianceContraction` | [`ELU.Probability.Gaussian.Comparison.GramCovarianceContraction`](../ELU/Probability/Gaussian/Comparison/GramCovarianceContraction.lean) |
| `ELU.Probability.GramCovarianceTaylor` | [`ELU.Probability.Gaussian.GramMatrices.Comparison.GramCovarianceTaylor`](../ELU/Probability/Gaussian/GramMatrices/Comparison/GramCovarianceTaylor.lean) |
| `ELU.Probability.GramEntryTail` | [`ELU.Probability.Gaussian.GramMatrices.Tails.GramEntryTail`](../ELU/Probability/Gaussian/GramMatrices/Tails/GramEntryTail.lean) |
| `ELU.Probability.GramNormalChange` | [`ELU.Probability.Gaussian.GramMatrices.Comparison.GramNormalChange`](../ELU/Probability/Gaussian/GramMatrices/Comparison/GramNormalChange.lean) |
| `ELU.Probability.GramProjection` | [`ELU.Probability.Gaussian.GramMatrices.GramProjection`](../ELU/Probability/Gaussian/GramMatrices/GramProjection.lean) |
| `ELU.Probability.GramSecondMoment` | [`ELU.Probability.Gaussian.GramMatrices.GramSecondMoment`](../ELU/Probability/Gaussian/GramMatrices/GramSecondMoment.lean) |
| `ELU.Probability.GramVarianceChange` | [`ELU.Probability.Gaussian.GramMatrices.Comparison.GramVarianceChange`](../ELU/Probability/Gaussian/GramMatrices/Comparison/GramVarianceChange.lean) |
| `ELU.Probability.GridMoment` | [`ELU.Probability.Conditional.GridMoment`](../ELU/Probability/Conditional/GridMoment.lean) |
| `ELU.Probability.IndependentFourth` | [`ELU.Probability.Gaussian.QuadraticForms.IndependentFourth`](../ELU/Probability/Gaussian/QuadraticForms/IndependentFourth.lean) |
| `ELU.Probability.IndependentNonnegative` | [`ELU.Probability.Moments.IndependentNonnegative`](../ELU/Probability/Moments/IndependentNonnegative.lean) |
| `ELU.Probability.IndependentQuadratic` | [`ELU.Probability.Gaussian.QuadraticForms.IndependentQuadratic`](../ELU/Probability/Gaussian/QuadraticForms/IndependentQuadratic.lean) |
| `ELU.Probability.IndependentSelection` | [`ELU.Probability.Conditional.IndependentSelection`](../ELU/Probability/Conditional/IndependentSelection.lean) |
| `ELU.Probability.IndependentSquares` | [`ELU.Probability.Gaussian.Concentration.IndependentSquares`](../ELU/Probability/Gaussian/Concentration/IndependentSquares.lean) |
| `ELU.Probability.LaplaceUniqueness` | [`ELU.Probability.Gaussian.Chaos.LaplaceUniqueness`](../ELU/Probability/Gaussian/Chaos/LaplaceUniqueness.lean) |
| `ELU.Probability.LayerTelescoping` | [`ELU.Probability.Resampling.LayerTelescoping`](../ELU/Probability/Resampling/LayerTelescoping.lean) |
| `ELU.Probability.LocalQuadraticMGF` | [`ELU.Probability.Moments.LocalQuadraticMGF`](../ELU/Probability/Moments/LocalQuadraticMGF.lean) |
| `ELU.Probability.MarginalEndpoints` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.MarginalEndpoints`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/MarginalEndpoints.lean) |
| `ELU.Probability.MarginalScore` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.MarginalScore`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/MarginalScore.lean) |
| `ELU.Probability.MarginalVariation` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.MarginalVariation`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/MarginalVariation.lean) |
| `ELU.Probability.MaximumMoment` | [`ELU.Probability.Moments.MaximumMoment`](../ELU/Probability/Moments/MaximumMoment.lean) |
| `ELU.Probability.MixtureComparison` | [`ELU.Probability.Distributions.MixtureComparison`](../ELU/Probability/Distributions/MixtureComparison.lean) |
| `ELU.Probability.MomentNorm` | [`ELU.Probability.Moments.MomentNorm`](../ELU/Probability/Moments/MomentNorm.lean) |
| `ELU.Probability.NoiseEvent` | [`ELU.Probability.Gaussian.Perturbation.Smoothing.NoiseEvent`](../ELU/Probability/Gaussian/Perturbation/Smoothing/NoiseEvent.lean) |
| `ELU.Probability.NoiseMoments` | [`ELU.Probability.Gaussian.Perturbation.Smoothing.NoiseMoments`](../ELU/Probability/Gaussian/Perturbation/Smoothing/NoiseMoments.lean) |
| `ELU.Probability.NoiseVariation` | [`ELU.Probability.Gaussian.Perturbation.Smoothing.NoiseVariation`](../ELU/Probability/Gaussian/Perturbation/Smoothing/NoiseVariation.lean) |
| `ELU.Probability.NormalizedGaussian` | [`ELU.Probability.Gaussian.Moments.NormalizedGaussian`](../ELU/Probability/Gaussian/Moments/NormalizedGaussian.lean) |
| `ELU.Probability.PairAverage` | [`ELU.Probability.Conditional.PairAverage`](../ELU/Probability/Conditional/PairAverage.lean) |
| `ELU.Probability.PairAverageSupport` | [`ELU.Probability.Conditional.PairAverageSupport`](../ELU/Probability/Conditional/PairAverageSupport.lean) |
| `ELU.Probability.PairSign` | [`ELU.Probability.Gaussian.Perturbation.Derivatives.PairSign`](../ELU/Probability/Gaussian/Perturbation/Derivatives/PairSign.lean) |
| `ELU.Probability.PairVariance` | [`ELU.Probability.Conditional.PairVariance`](../ELU/Probability/Conditional/PairVariance.lean) |
| `ELU.Probability.PairedConvolution` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedConvolution`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/PairedConvolution.lean) |
| `ELU.Probability.PairedEvents` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedEvents`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/PairedEvents.lean) |
| `ELU.Probability.PairedFunctional` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedFunctional`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/PairedFunctional.lean) |
| `ELU.Probability.PairedNoise` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedNoise`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/PairedNoise.lean) |
| `ELU.Probability.PairedReflection` | [`ELU.Probability.Gaussian.Perturbation.Derivatives.PairedReflection`](../ELU/Probability/Gaussian/Perturbation/Derivatives/PairedReflection.lean) |
| `ELU.Probability.PairedStandardization` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedStandardization`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/PairedStandardization.lean) |
| `ELU.Probability.ProductDensity` | [`ELU.Probability.Gaussian.Likelihood.ProductDensity`](../ELU/Probability/Gaussian/Likelihood/ProductDensity.lean) |
| `ELU.Probability.ProductResampling` | [`ELU.Probability.Resampling.ProductResampling`](../ELU/Probability/Resampling/ProductResampling.lean) |
| `ELU.Probability.ProductThirdMoment` | [`ELU.Probability.Gaussian.Moments.ProductThirdMoment`](../ELU/Probability/Gaussian/Moments/ProductThirdMoment.lean) |
| `ELU.Probability.ProjectedGramTail` | [`ELU.Probability.Gaussian.GramMatrices.Tails.ProjectedGramTail`](../ELU/Probability/Gaussian/GramMatrices/Tails/ProjectedGramTail.lean) |
| `ELU.Probability.QuadraticArrayLaw` | [`ELU.Probability.Gaussian.CharacteristicFunctions.QuadraticArrayLaw`](../ELU/Probability/Gaussian/CharacteristicFunctions/QuadraticArrayLaw.lean) |
| `ELU.Probability.QuadraticBlock` | [`ELU.Probability.Gaussian.QuadraticForms.QuadraticBlock`](../ELU/Probability/Gaussian/QuadraticForms/QuadraticBlock.lean) |
| `ELU.Probability.QuadraticCharacteristic` | [`ELU.Probability.Gaussian.CharacteristicFunctions.QuadraticCharacteristic`](../ELU/Probability/Gaussian/CharacteristicFunctions/QuadraticCharacteristic.lean) |
| `ELU.Probability.QuadraticContraction` | [`ELU.Probability.Gaussian.QuadraticForms.QuadraticContraction`](../ELU/Probability/Gaussian/QuadraticForms/QuadraticContraction.lean) |
| `ELU.Probability.QuadraticEventMoment` | [`ELU.Probability.Moments.QuadraticEventMoment`](../ELU/Probability/Moments/QuadraticEventMoment.lean) |
| `ELU.Probability.QuadraticLevelTail` | [`ELU.Probability.Gaussian.Concentration.QuadraticLevelTail`](../ELU/Probability/Gaussian/Concentration/QuadraticLevelTail.lean) |
| `ELU.Probability.ResidualDirection` | [`ELU.Probability.Gaussian.Moments.ResidualDirection`](../ELU/Probability/Gaussian/Moments/ResidualDirection.lean) |
| `ELU.Probability.ResidualMoment` | [`ELU.Probability.Gaussian.Moments.ResidualMoment`](../ELU/Probability/Gaussian/Moments/ResidualMoment.lean) |
| `ELU.Probability.RowSign` | [`ELU.Probability.Gaussian.Perturbation.Derivatives.RowSign`](../ELU/Probability/Gaussian/Perturbation/Derivatives/RowSign.lean) |
| `ELU.Probability.ScoreComponents` | [`ELU.Probability.Gaussian.Perturbation.Derivatives.ScoreComponents`](../ELU/Probability/Gaussian/Perturbation/Derivatives/ScoreComponents.lean) |
| `ELU.Probability.ScoreLinear` | [`ELU.Probability.Gaussian.Perturbation.Derivatives.ScoreLinear`](../ELU/Probability/Gaussian/Perturbation/Derivatives/ScoreLinear.lean) |
| `ELU.Probability.ScoreReflection` | [`ELU.Probability.Gaussian.Perturbation.Derivatives.ScoreReflection`](../ELU/Probability/Gaussian/Perturbation/Derivatives/ScoreReflection.lean) |
| `ELU.Probability.SecondBound` | [`ELU.Probability.Gaussian.Perturbation.Smoothing.SecondBound`](../ELU/Probability/Gaussian/Perturbation/Smoothing/SecondBound.lean) |
| `ELU.Probability.SectionComparison` | [`ELU.Probability.Gaussian.GramMatrices.Tails.SectionComparison`](../ELU/Probability/Gaussian/GramMatrices/Tails/SectionComparison.lean) |
| `ELU.Probability.SelectedGaussianProducts` | [`ELU.Probability.Conditional.SelectedGaussianProducts`](../ELU/Probability/Conditional/SelectedGaussianProducts.lean) |
| `ELU.Probability.SharedGram` | [`ELU.Probability.Gaussian.GramMatrices.Tails.SharedGram`](../ELU/Probability/Gaussian/GramMatrices/Tails/SharedGram.lean) |
| `ELU.Probability.ShiftedArray` | [`ELU.Probability.Gaussian.Arrays.ShiftedArray`](../ELU/Probability/Gaussian/Arrays/ShiftedArray.lean) |
| `ELU.Probability.ShiftedRestriction` | [`ELU.Probability.Gaussian.Arrays.ShiftedRestriction`](../ELU/Probability/Gaussian/Arrays/ShiftedRestriction.lean) |
| `ELU.Probability.SignedEventChange` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.SignedEventChange`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/SignedEventChange.lean) |
| `ELU.Probability.SingleCrossScore` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.SingleCrossScore`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/SingleCrossScore.lean) |
| `ELU.Probability.SingleMarginChange` | [`ELU.Probability.Gaussian.Perturbation.PairedArrays.SingleMarginChange`](../ELU/Probability/Gaussian/Perturbation/PairedArrays/SingleMarginChange.lean) |
| `ELU.Probability.SquareCharacteristic` | [`ELU.Probability.Gaussian.CharacteristicFunctions.SquareCharacteristic`](../ELU/Probability/Gaussian/CharacteristicFunctions/SquareCharacteristic.lean) |
| `ELU.Probability.SquaredWeight` | [`ELU.Probability.Moments.SquaredWeight`](../ELU/Probability/Moments/SquaredWeight.lean) |
| `ELU.Probability.StandardCoupling` | [`ELU.Probability.Gaussian.Chaos.StandardCoupling`](../ELU/Probability/Gaussian/Chaos/StandardCoupling.lean) |
| `ELU.Probability.TailThreshold` | [`ELU.Probability.Distributions.TailThreshold`](../ELU/Probability/Distributions/TailThreshold.lean) |
| `ELU.Probability.ThirdMoment` | [`ELU.Probability.Moments.ThirdMoment`](../ELU/Probability/Moments/ThirdMoment.lean) |
| `ELU.Probability.ThreeProductBound` | [`ELU.Probability.Moments.ThreeProductBound`](../ELU/Probability/Moments/ThreeProductBound.lean) |
| `ELU.Probability.UnitDirection` | [`ELU.Probability.Gaussian.Moments.UnitDirection`](../ELU/Probability/Gaussian/Moments/UnitDirection.lean) |
| `ELU.Probability.VarianceComponents` | [`ELU.Probability.Conditional.VarianceComponents`](../ELU/Probability/Conditional/VarianceComponents.lean) |
| `ELU.Probability.VarianceEvent` | [`ELU.Probability.Gaussian.Likelihood.VarianceEvent`](../ELU/Probability/Gaussian/Likelihood/VarianceEvent.lean) |
| `ELU.Probability.VarianceInflation` | [`ELU.Probability.Gaussian.Likelihood.VarianceInflation`](../ELU/Probability/Gaussian/Likelihood/VarianceInflation.lean) |
| `ELU.Probability.VariancePath` | [`ELU.Probability.Gaussian.Likelihood.VariancePath`](../ELU/Probability/Gaussian/Likelihood/VariancePath.lean) |
| `ELU.Probability.VarianceScore` | [`ELU.Probability.Gaussian.Likelihood.VarianceScore`](../ELU/Probability/Gaussian/Likelihood/VarianceScore.lean) |
| `ELU.Probability.VarianceScoreBound` | [`ELU.Probability.Gaussian.Likelihood.VarianceScoreBound`](../ELU/Probability/Gaussian/Likelihood/VarianceScoreBound.lean) |
| `ELU.Probability.VarianceTilt` | [`ELU.Probability.Gaussian.Likelihood.VarianceTilt`](../ELU/Probability/Gaussian/Likelihood/VarianceTilt.lean) |
| `ELU.Probability.VarianceTransport` | [`ELU.Probability.Gaussian.Likelihood.VarianceTransport`](../ELU/Probability/Gaussian/Likelihood/VarianceTransport.lean) |
| `ELU.Probability.WeightedGram` | [`ELU.Probability.Gaussian.GramMatrices.WeightedGram`](../ELU/Probability/Gaussian/GramMatrices/WeightedGram.lean) |
| `ELU.Probability.WeightedProductTail` | [`ELU.Probability.Gaussian.Concentration.WeightedProductTail`](../ELU/Probability/Gaussian/Concentration/WeightedProductTail.lean) |
| `ELU.Probability.WeightedSelection` | [`ELU.Probability.Conditional.WeightedSelection`](../ELU/Probability/Conditional/WeightedSelection.lean) |
| `ELU.Probability.WickExponential` | [`ELU.Probability.Gaussian.Chaos.WickExponential`](../ELU/Probability/Gaussian/Chaos/WickExponential.lean) |
| `ELU.Probability.WickSeries` | [`ELU.Probability.Gaussian.Chaos.WickSeries`](../ELU/Probability/Gaussian/Chaos/WickSeries.lean) |

</details>

<details>
<summary>Statistics (57)</summary>

| Earlier import | Current import |
|---|---|
| `ELU.Algebra.BlockRegression` | [`ELU.Statistics.Regression.BlockRegression`](../ELU/Statistics/Regression/BlockRegression.lean) |
| `ELU.Algebra.CalibratedChoice` | [`ELU.Statistics.Selection.CalibratedChoice`](../ELU/Statistics/Selection/CalibratedChoice.lean) |
| `ELU.Algebra.FiniteOptimizer` | [`ELU.Statistics.Selection.FiniteOptimizer`](../ELU/Statistics/Selection/FiniteOptimizer.lean) |
| `ELU.Algebra.RegressionBound` | [`ELU.Statistics.Covariance.RegressionBound`](../ELU/Statistics/Covariance/RegressionBound.lean) |
| `ELU.Algebra.ResidualGramChange` | [`ELU.Statistics.Covariance.ResidualGramChange`](../ELU/Statistics/Covariance/ResidualGramChange.lean) |
| `ELU.Algebra.ResidualProjection` | [`ELU.Statistics.Regression.ResidualProjection`](../ELU/Statistics/Regression/ResidualProjection.lean) |
| `ELU.Algebra.SampleCorrelation` | [`ELU.Statistics.Covariance.SampleCorrelation`](../ELU/Statistics/Covariance/SampleCorrelation.lean) |
| `ELU.Algebra.SignedTails` | [`ELU.Statistics.Selection.SignedTails`](../ELU/Statistics/Selection/SignedTails.lean) |
| `ELU.Algebra.SparseExceptions` | [`ELU.Statistics.Selection.SparseExceptions`](../ELU/Statistics/Selection/SparseExceptions.lean) |
| `ELU.Analysis.WeightedRMS` | [`ELU.Statistics.Decision.WeightedRMS`](../ELU/Statistics/Decision/WeightedRMS.lean) |
| `ELU.Probability.BlockAveraging` | [`ELU.Statistics.Selection.BlockAveraging`](../ELU/Statistics/Selection/BlockAveraging.lean) |
| `ELU.Probability.BlockComparison` | [`ELU.Statistics.Selection.BlockComparison`](../ELU/Statistics/Selection/BlockComparison.lean) |
| `ELU.Probability.BlockResidual` | [`ELU.Statistics.Regression.BlockResidual`](../ELU/Statistics/Regression/BlockResidual.lean) |
| `ELU.Probability.CalibratedRegret` | [`ELU.Statistics.Selection.CalibratedRegret`](../ELU/Statistics/Selection/CalibratedRegret.lean) |
| `ELU.Probability.CyclicBlocks` | [`ELU.Statistics.Selection.CyclicBlocks`](../ELU/Statistics/Selection/CyclicBlocks.lean) |
| `ELU.Probability.EmpiricalCDF` | [`ELU.Statistics.EmpiricalDistributions.EmpiricalCDF`](../ELU/Statistics/EmpiricalDistributions/EmpiricalCDF.lean) |
| `ELU.Probability.EmpiricalComparison` | [`ELU.Statistics.EmpiricalDistributions.EmpiricalComparison`](../ELU/Statistics/EmpiricalDistributions/EmpiricalComparison.lean) |
| `ELU.Probability.EmpiricalInversion` | [`ELU.Statistics.EmpiricalDistributions.EmpiricalInversion`](../ELU/Statistics/EmpiricalDistributions/EmpiricalInversion.lean) |
| `ELU.Probability.EmpiricalMoments` | [`ELU.Statistics.EmpiricalDistributions.EmpiricalMoments`](../ELU/Statistics/EmpiricalDistributions/EmpiricalMoments.lean) |
| `ELU.Probability.EmpiricalQuantile` | [`ELU.Statistics.EmpiricalDistributions.EmpiricalQuantile`](../ELU/Statistics/EmpiricalDistributions/EmpiricalQuantile.lean) |
| `ELU.Probability.EmpiricalTransfer` | [`ELU.Statistics.EmpiricalDistributions.EmpiricalTransfer`](../ELU/Statistics/EmpiricalDistributions/EmpiricalTransfer.lean) |
| `ELU.Probability.GaussianBlockRegression` | [`ELU.Statistics.Regression.GaussianBlockRegression`](../ELU/Statistics/Regression/GaussianBlockRegression.lean) |
| `ELU.Probability.GaussianEmpiricalCDF` | [`ELU.Statistics.EmpiricalDistributions.GaussianEmpiricalCDF`](../ELU/Statistics/EmpiricalDistributions/GaussianEmpiricalCDF.lean) |
| `ELU.Probability.GaussianIQR` | [`ELU.Statistics.EmpiricalDistributions.GaussianIQR`](../ELU/Statistics/EmpiricalDistributions/GaussianIQR.lean) |
| `ELU.Probability.GaussianPower` | [`ELU.Statistics.Selection.GaussianPower`](../ELU/Statistics/Selection/GaussianPower.lean) |
| `ELU.Probability.GaussianQuartile` | [`ELU.Statistics.EmpiricalDistributions.GaussianQuartile`](../ELU/Statistics/EmpiricalDistributions/GaussianQuartile.lean) |
| `ELU.Probability.GaussianRegression` | [`ELU.Statistics.Regression.GaussianRegression`](../ELU/Statistics/Regression/GaussianRegression.lean) |
| `ELU.Probability.GramProjectionRate` | [`ELU.Statistics.Covariance.GramProjectionRate`](../ELU/Statistics/Covariance/GramProjectionRate.lean) |
| `ELU.Probability.IndependentColumnMaps` | [`ELU.Statistics.Regression.IndependentColumnMaps`](../ELU/Statistics/Regression/IndependentColumnMaps.lean) |
| `ELU.Probability.IndependentGramProjection` | [`ELU.Statistics.Covariance.IndependentGramProjection`](../ELU/Statistics/Covariance/IndependentGramProjection.lean) |
| `ELU.Probability.IndicatorMatrix` | [`ELU.Statistics.Selection.IndicatorMatrix`](../ELU/Statistics/Selection/IndicatorMatrix.lean) |
| `ELU.Probability.LabelPrior` | [`ELU.Statistics.Decision.LabelPrior`](../ELU/Statistics/Decision/LabelPrior.lean) |
| `ELU.Probability.LabelTesting` | [`ELU.Statistics.Decision.LabelTesting`](../ELU/Statistics/Decision/LabelTesting.lean) |
| `ELU.Probability.MatrixChoice` | [`ELU.Statistics.Selection.MatrixChoice`](../ELU/Statistics/Selection/MatrixChoice.lean) |
| `ELU.Probability.MeasurableOptimizer` | [`ELU.Statistics.Selection.MeasurableOptimizer`](../ELU/Statistics/Selection/MeasurableOptimizer.lean) |
| `ELU.Probability.PairEmpiricalCDF` | [`ELU.Statistics.EmpiricalDistributions.PairEmpiricalCDF`](../ELU/Statistics/EmpiricalDistributions/PairEmpiricalCDF.lean) |
| `ELU.Probability.ProbabilityMoment` | [`ELU.Statistics.EmpiricalDistributions.ProbabilityMoment`](../ELU/Statistics/EmpiricalDistributions/ProbabilityMoment.lean) |
| `ELU.Probability.QuadraticChange` | [`ELU.Statistics.Selection.QuadraticChange`](../ELU/Statistics/Selection/QuadraticChange.lean) |
| `ELU.Probability.QuadraticMixture` | [`ELU.Statistics.Selection.QuadraticMixture`](../ELU/Statistics/Selection/QuadraticMixture.lean) |
| `ELU.Probability.RandomQuadraticBlock` | [`ELU.Statistics.Selection.RandomQuadraticBlock`](../ELU/Statistics/Selection/RandomQuadraticBlock.lean) |
| `ELU.Probability.RegressionCoordinates` | [`ELU.Statistics.Covariance.RegressionCoordinates`](../ELU/Statistics/Covariance/RegressionCoordinates.lean) |
| `ELU.Probability.RelativeRMSE` | [`ELU.Statistics.Decision.RelativeRMSE`](../ELU/Statistics/Decision/RelativeRMSE.lean) |
| `ELU.Probability.RemovedCovariance` | [`ELU.Statistics.Regression.RemovedCovariance`](../ELU/Statistics/Regression/RemovedCovariance.lean) |
| `ELU.Probability.ResidualGramTail` | [`ELU.Statistics.Covariance.ResidualGramTail`](../ELU/Statistics/Covariance/ResidualGramTail.lean) |
| `ELU.Probability.ResidualLoad` | [`ELU.Statistics.Regression.ResidualLoad`](../ELU/Statistics/Regression/ResidualLoad.lean) |
| `ELU.Probability.ResidualLoadMoment` | [`ELU.Statistics.Regression.ResidualLoadMoment`](../ELU/Statistics/Regression/ResidualLoadMoment.lean) |
| `ELU.Probability.RootMeanSquare` | [`ELU.Statistics.Decision.RootMeanSquare`](../ELU/Statistics/Decision/RootMeanSquare.lean) |
| `ELU.Probability.SampleCovariance` | [`ELU.Statistics.Covariance.SampleCovariance`](../ELU/Statistics/Covariance/SampleCovariance.lean) |
| `ELU.Probability.SampleMean` | [`ELU.Statistics.Regression.SampleMean`](../ELU/Statistics/Regression/SampleMean.lean) |
| `ELU.Probability.SelectionCount` | [`ELU.Statistics.Selection.SelectionCount`](../ELU/Statistics/Selection/SelectionCount.lean) |
| `ELU.Probability.SelectionMatrix` | [`ELU.Statistics.Selection.SelectionMatrix`](../ELU/Statistics/Selection/SelectionMatrix.lean) |
| `ELU.Probability.SelectionRows` | [`ELU.Statistics.Selection.SelectionRows`](../ELU/Statistics/Selection/SelectionRows.lean) |
| `ELU.Probability.SelectionTails` | [`ELU.Statistics.Selection.SelectionTails`](../ELU/Statistics/Selection/SelectionTails.lean) |
| `ELU.Probability.SelectionVariance` | [`ELU.Statistics.Selection.SelectionVariance`](../ELU/Statistics/Selection/SelectionVariance.lean) |
| `ELU.Probability.SparseEmpiricalCDF` | [`ELU.Statistics.EmpiricalDistributions.SparseEmpiricalCDF`](../ELU/Statistics/EmpiricalDistributions/SparseEmpiricalCDF.lean) |
| `ELU.Probability.ThresholdCrossing` | [`ELU.Statistics.Selection.ThresholdCrossing`](../ELU/Statistics/Selection/ThresholdCrossing.lean) |
| `ELU.Probability.TwoPriorRisk` | [`ELU.Statistics.Decision.TwoPriorRisk`](../ELU/Statistics/Decision/TwoPriorRisk.lean) |

</details>
