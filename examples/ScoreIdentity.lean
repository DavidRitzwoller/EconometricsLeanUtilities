module

import ELU.Algebra.ScoreIdentity
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Exact score-identity examples

The reference coefficients below are deliberately different from the OLS fit.
Their residual vector has nonzero mean, illustrating that the algebraic score
identity needs no mean-zero or correctly specified error assumption.
-/

open scoped BigOperators
open ELU

-- Reference intercept 2, treatment slope 1, and exposure slope 3 give this error vector.
example : referenceResidual ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3]
    2 1 3 = ![-1, -1, -7, -5] := by
  ext i
  fin_cases i <;> norm_num [referenceResidual]

-- These reference errors do not have sample mean zero.
example : sampleMean
    (referenceResidual ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] 2 1 3) =
      -7 / 2 := by
  norm_num [referenceResidual, sampleMean, Fin.sum_univ_succ]

-- The score is 1, and residual exposure has squared sum 1.
example :
    (∑ i, residualize ![(0 : ℝ), 1, 2, 3] ![0, 0, 1, 1] i *
      referenceResidual ![1, 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] 2 1 3 i) = 1 ∧
    (∑ i, (residualize ![(0 : ℝ), 1, 2, 3] ![0, 0, 1, 1] i) ^ 2) = 1 := by
  constructor <;>
    norm_num [referenceResidual, residualize, center, sampleMean, Fin.sum_univ_succ]

-- The OLS exposure coefficient is 4, so its difference from the reference slope is 1.
example : fwlExposure ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] - 3 = 1 := by
  norm_num [fwlExposure, residualize, center, sampleMean, Fin.sum_univ_succ]

-- Multiplying both terms by n^{-2}=1/16 preserves their ratio.
example :
    ((4 : ℝ) ^ 2)⁻¹ *
      (∑ i, residualize ![(0 : ℝ), 1, 2, 3] ![0, 0, 1, 1] i *
        referenceResidual ![1, 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] 2 1 3 i) = 1 / 16 ∧
    ((4 : ℝ) ^ 2)⁻¹ *
      (∑ i, (residualize ![(0 : ℝ), 1, 2, 3] ![0, 0, 1, 1] i) ^ 2) = 1 / 16 := by
  constructor <;>
    norm_num [referenceResidual, residualize, center, sampleMean, Fin.sum_univ_succ]

-- Dropping positive residual variation can make the score identity false.
-- Here exposure equals treatment, Q=0, and total division gives RHS 0 but LHS -1.
example :
    fwlExposure ![(0 : ℝ), 1] ![0, 1] ![0, 1] - 1 ≠
      (∑ i, residualize ![(0 : ℝ), 1] ![0, 1] i *
        referenceResidual ![0, 1] ![0, 1] ![0, 1] 0 0 1 i) /
      (∑ i, (residualize ![(0 : ℝ), 1] ![0, 1] i) ^ 2) := by
  norm_num [fwlExposure, referenceResidual, residualize, center, sampleMean,
    Fin.sum_univ_succ]

-- The general identity applies on this sample for every choice of reference coefficients.
example (a0 t0 h0 : ℝ) :
    4 - h0 =
      (∑ i, residualize ![(0 : ℝ), 1, 2, 3] ![0, 0, 1, 1] i *
        referenceResidual ![1, 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] a0 t0 h0 i) /
      (∑ i, (residualize ![(0 : ℝ), 1, 2, 3] ![0, 0, 1, 1] i) ^ 2) := by
  have hw : 0 < ∑ i, (center ![(0 : ℝ), 0, 1, 1] i) ^ 2 := by
    norm_num [center, sampleMean, Fin.sum_univ_succ]
  have hd : 0 < ∑ i, (residualize ![(0 : ℝ), 1, 2, 3] ![0, 0, 1, 1] i) ^ 2 := by
    norm_num [residualize, center, sampleMean, Fin.sum_univ_succ]
  have hf : fwlExposure ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] = 4 := by
    norm_num [fwlExposure, residualize, center, sampleMean, Fin.sum_univ_succ]
  simpa only [hf] using
    fwlExposure_sub_eq_score ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3]
      hw hd a0 t0 h0

-- Any minimizing triple has exposure-coefficient error 1 for reference slope 3.
example (a t h : ℝ)
    (hmin : ∀ a' t' h',
      regressionLoss ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] a t h ≤
        regressionLoss ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] a' t' h') :
    h - 3 = 1 := by
  have hw : 0 < ∑ i, (center ![(0 : ℝ), 0, 1, 1] i) ^ 2 := by
    norm_num [center, sampleMean, Fin.sum_univ_succ]
  have hd : 0 < ∑ i, (residualize ![(0 : ℝ), 1, 2, 3] ![0, 0, 1, 1] i) ^ 2 := by
    norm_num [residualize, center, sampleMean, Fin.sum_univ_succ]
  have hscore := olsExposure_sub_eq_score
    ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] hw hd a t h hmin 2 1 3
  norm_num [referenceResidual, residualize, center, sampleMean, Fin.sum_univ_succ] at hscore
  exact hscore

-- The normalized OLS endpoint yields the same coefficient error.
example (a t h : ℝ)
    (hmin : ∀ a' t' h',
      regressionLoss ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] a t h ≤
        regressionLoss ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] a' t' h') :
    h - 3 = 1 := by
  have hw : 0 < ∑ i, (center ![(0 : ℝ), 0, 1, 1] i) ^ 2 := by
    norm_num [center, sampleMean, Fin.sum_univ_succ]
  have hd : 0 < ∑ i, (residualize ![(0 : ℝ), 1, 2, 3] ![0, 0, 1, 1] i) ^ 2 := by
    norm_num [residualize, center, sampleMean, Fin.sum_univ_succ]
  have hscore := olsExposure_sub_eq_normalized_score
    ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] hw hd a t h hmin 2 1 3
  norm_num [referenceResidual, residualize, center, sampleMean, Fin.sum_univ_succ] at hscore
  exact hscore
