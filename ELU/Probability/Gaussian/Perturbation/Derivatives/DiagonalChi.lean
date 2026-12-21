/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Likelihood.DiagonalGaussian
public import ELU.Probability.Gaussian.Likelihood.GaussianVarianceMGF
public import ELU.Probability.Moments.LocalQuadraticMGF
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Centered quadratic scores in independent normal coordinates
-/

@[expose] public section
open MeasureTheory Real Finset
namespace ELU

variable {I : Type*} [Fintype I] {u a : I → ℝ} {t : ℝ}

theorem diagonalNormal_integral_change {v : I → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (W : (I → ℝ) → ℝ) :
    (∫ x, W x ∂diagonalNormal v) =
      ∫ x, exp (diagonalLogRatio u v x) * W x ∂diagonalNormal u := by
  rw [diagonalNormal_change hu hv, integral_withDensity_eq_integral_toReal_smul
    (measurable_diagonalLogRatio u v).exp.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

/-- Weighted sum of centered, standardized coordinate squares. -/
noncomputable def diagonalChi (u a x : I → ℝ) : ℝ :=
  ∑ i, a i * (x i ^ 2 / u i - 1)

theorem diagonalChi_mgf (hu : ∀ i, 0 < u i) (ht : ∀ i, 0 < 1 - 2 * (t * a i)) :
    (∫ x, exp (t * diagonalChi u a x) ∂diagonalNormal u) =
      exp (∑ i, chiLog (t * a i)) := by
  let v (i : I) := u i / (1 - 2 * (t * a i))
  have hv (i) : 0 < v i := div_pos (hu i) (ht i)
  have he := diagonalNormal_integral_change hu hv (fun _ ↦ exp (∑ i, chiLog (t * a i)))
  rw [integral_const, probReal_univ, one_smul] at he
  refine Eq.trans (integral_congr_ae (.of_forall fun x ↦ ?_)) he.symm
  change exp (t * diagonalChi u a x) =
    exp (diagonalLogRatio u v x) * exp (∑ i, chiLog (t * a i))
  rw [← Real.exp_add, diagonalLogRatio, ← Finset.sum_add_distrib, diagonalChi, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc]
  simpa only [Nat.cast_one, one_mul, v] using
    (varianceLogRatio_tilt 1 (hu i) (ht i) (x i ^ 2)).symm

theorem diagonalChi_control (hu : ∀ i, 0 < u i) (ha : ∀ i, |a i| ≤ 1) :
    LocalQuadraticMGF (diagonalNormal u) (diagonalChi u a) (Fintype.card I) := by
  intro t ht
  have he (i : I) : |t * a i| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (ha i)
  have hh (i : I) : 0 < 1 - 2 * (t * a i) := by
    linarith only [(abs_le.mp ((he i).trans ht)).2]
  have hi := diagonalChi_mgf hu hh
  refine ⟨?_,hi.trans_le (Real.exp_le_exp.mpr ?_)⟩
  · by_contra hn
    rw [integral_undef hn] at hi
    exact (Real.exp_pos _).ne hi
  calc
    _ ≤ ∑ _ : I, 4 * t ^ 2 := by
      refine sum_le_sum fun i _ ↦ (chiLog_upper ((he i).trans ht)).trans ?_
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (he i)) (by norm_num)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

end ELU
