module

import ELU.Algebra.FWL
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# FWL examples and boundary checks

The four-observation example has positive treatment and residual exposure variation,
a nonzero treatment correction in the exposure, and a positive minimized loss.
The last example shows why the residual exposure variation assumption matters.
-/

open scoped BigOperators
open ELU

-- Both variation assumptions hold together for this binary-treatment sample.
example :
    0 < ∑ i, (center ![(0 : ℝ), 0, 1, 1] i) ^ 2 := by
  norm_num [center, sampleMean, Fin.sum_univ_succ]

example :
    0 < ∑ i, (residualize ![(0 : ℝ), 1, 2, 3] ![0, 0, 1, 1] i) ^ 2 := by
  norm_num [residualize, center, sampleMean, Fin.sum_univ_succ]

-- The coefficients use all three columns, with a nonzero partialling-out correction.
example : fwlExposure ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] = 4 := by
  norm_num [fwlExposure, residualize, center, sampleMean, Fin.sum_univ_succ]

example : fwlTreatment ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] = -6 := by
  norm_num [fwlTreatment, fwlExposure, residualize, center, sampleMean, Fin.sum_univ_succ]

example : fwlIntercept ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] = 1 / 2 := by
  norm_num [fwlIntercept, fwlTreatment, fwlExposure, residualize, center, sampleMean,
    Fin.sum_univ_succ]

-- Unlike a saturated exact-fit example, this one retains positive unexplained variation.
example : regressionLoss ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3]
    (1 / 2) (-6) 4 = 1 := by
  norm_num [regressionLoss, Fin.sum_univ_succ]

-- Applying the general minimization theorem certifies this fit against EVERY triple.
example (a t h : ℝ) :
    regressionLoss ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] (1 / 2) (-6) 4 ≤
      regressionLoss ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] a t h := by
  have hw : 0 < ∑ i, (center ![(0 : ℝ), 0, 1, 1] i) ^ 2 := by
    norm_num [center, sampleMean, Fin.sum_univ_succ]
  have hd : 0 < ∑ i, (residualize ![(0 : ℝ), 1, 2, 3] ![0, 0, 1, 1] i) ^ 2 := by
    norm_num [residualize, center, sampleMean, Fin.sum_univ_succ]
  have hmin := fwl_minimizes ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] hw hd a t h
  norm_num [fwlIntercept, fwlTreatment, fwlExposure, residualize, center, sampleMean,
    Fin.sum_univ_succ] at hmin
  exact hmin

-- The same sample also illustrates the full uniqueness conclusion.
example (a t h : ℝ) :
    (∀ a' t' h',
      regressionLoss ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] a t h ≤
        regressionLoss ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] a' t' h') ↔
      a = 1 / 2 ∧ t = -6 ∧ h = 4 := by
  have hw : 0 < ∑ i, (center ![(0 : ℝ), 0, 1, 1] i) ^ 2 := by
    norm_num [center, sampleMean, Fin.sum_univ_succ]
  have hd : 0 < ∑ i, (residualize ![(0 : ℝ), 1, 2, 3] ![0, 0, 1, 1] i) ^ 2 := by
    norm_num [residualize, center, sampleMean, Fin.sum_univ_succ]
  have hiff := fwl_minimizer_iff ![(1 : ℝ), 4, 2, 7] ![0, 0, 1, 1] ![0, 1, 2, 3] hw hd a t h
  norm_num [fwlIntercept, fwlTreatment, fwlExposure, residualize, center, sampleMean,
    Fin.sum_univ_succ] at hiff
  exact hiff

-- If exposure equals treatment, distinct coefficient triples can fit equally well.
example : regressionLoss ![(0 : ℝ), 1] ![0, 1] ![0, 1] 0 1 0 = 0 ∧
    regressionLoss ![(0 : ℝ), 1] ![0, 1] ![0, 1] 0 0 1 = 0 := by
  constructor <;> norm_num [regressionLoss, Fin.sum_univ_succ]
