module

import ELU.Algebra.LeastSquares
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# Least squares with a singular design

The outcome (-1, 1) and two zero regressors satisfy the normal equations at
zero coefficients. The positive minimum loss is attained by different slopes.
This tests the general normal-equation result without assuming unique coefficients.
-/

open ELU

example (a t h : ℝ) :
    regressionLoss ![(-1 : ℝ), 1] ![0, 0] ![0, 0] 0 0 0 ≤
      regressionLoss ![(-1 : ℝ), 1] ![0, 0] ![0, 0] a t h := by
  apply regressionLoss_min_of_normal
  all_goals norm_num [Fin.sum_univ_two]

example : regressionLoss ![(-1 : ℝ), 1] ![0, 0] ![0, 0] 0 0 0 = 2 := by
  norm_num [regressionLoss, Fin.sum_univ_two]

example : regressionLoss ![(-1 : ℝ), 1] ![0, 0] ![0, 0] 0 7 (-2) =
    regressionLoss ![(-1 : ℝ), 1] ![0, 0] ![0, 0] 0 0 0 := by
  norm_num [regressionLoss, Fin.sum_univ_two]
