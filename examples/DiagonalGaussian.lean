import ELU.Probability.Gaussian.Likelihood.DiagonalGaussian
import ELU.Analysis.Inequalities.LogVarianceGap

open ELU MeasureTheory Real Matrix

-- Two independent coordinates with unequal variances.
example : GaussianVector (diagonalNormal ![1, 2]) id (diagonal ![1, 2]) :=
  gaussianVector_diagonal (by intro i; fin_cases i <;> norm_num)

example : (∫ x, diagonalLogRatio 1 ![1, 2] x ∂diagonalNormal ![1, 2]) =
    (1 - log 2) / 2 := by
  rw [diagonalLogRatio_mean (by intro i; fin_cases i <;> norm_num)]
  norm_num [Fin.sum_univ_two]

example : (1 : ℝ) / 3 - 1 - log (1 / 3) ≤ (1 / 3 - 1) ^ 2 :=
  variance_divergence_le_square le_rfl
