/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Residualization
public import ELU.Algebra.LeastSquares

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Finite-sample Frisch–Waugh–Lovell coefficients

The coefficient formulas are total real expressions. Their interpretation as
the unique least-squares coefficients requires positive centered treatment sum
of squares and positive residual exposure sum of squares. Argument order is
outcome `y`, treatment `w`, exposure `d`.
-/

@[expose] public section

open scoped BigOperators

namespace ELU

variable {n : ℕ}

/-- The FWL exposure ratio. Its denominator condition is stated in the theorems. -/
noncomputable def fwlExposure (y w d : Fin n → ℝ) : ℝ :=
  (∑ i, residualize d w i * y i) / (∑ i, (residualize d w i) ^ 2)

/-- The treatment coefficient accompanying the FWL exposure ratio. -/
noncomputable def fwlTreatment (y w d : Fin n → ℝ) : ℝ :=
  (∑ i, center y i * center w i) / (∑ i, (center w i) ^ 2) -
    fwlExposure y w d * ((∑ i, center d i * center w i) / (∑ i, (center w i) ^ 2))

/-- The intercept accompanying the FWL exposure and treatment coefficients. -/
noncomputable def fwlIntercept (y w d : Fin n → ℝ) : ℝ :=
  sampleMean y - fwlTreatment y w d * sampleMean w - fwlExposure y w d * sampleMean d

/-- Cross-products with residualized exposure ignore the removed intercept and
treatment components of the other vector. -/
theorem sum_residualize_mul_residualize (d x w : Fin n → ℝ)
    (hw : 0 < ∑ i, (center w i) ^ 2) :
    ∑ i, residualize d w i * residualize x w i =
      ∑ i, residualize d w i * x i := by
  let b := (∑ i, center x i * center w i) / (∑ i, (center w i) ^ 2)
  calc
    ∑ i, residualize d w i * residualize x w i =
        ∑ i, (residualize d w i * x i - sampleMean x * residualize d w i -
          b * (residualize d w i * center w i)) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [residualize, center, b]
      ring
    _ = ∑ i, residualize d w i * x i := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_residualize, mul_zero, sub_zero, ← Finset.mul_sum,
        sum_residualize_mul_center d w hw, mul_zero, sub_zero]

/-- The original-regressor error equals the error in the residualized regression. -/
theorem fwl_residual_eq (y w d : Fin n → ℝ) (i : Fin n) :
    y i - fwlIntercept y w d - fwlTreatment y w d * w i - fwlExposure y w d * d i =
      residualize y w i - fwlExposure y w d * residualize d w i := by
  simp only [fwlIntercept, fwlTreatment, residualize, center]
  ring

/-- The proposed regression errors sum to zero. -/
theorem fwl_normal_sum (y w d : Fin n → ℝ) :
    ∑ i, (y i - fwlIntercept y w d - fwlTreatment y w d * w i -
      fwlExposure y w d * d i) = 0 := by
  simp only [fwl_residual_eq, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_residualize, mul_zero, sub_self]

/-- The proposed regression errors are orthogonal to treatment. -/
theorem fwl_normal_treatment (y w d : Fin n → ℝ)
    (hw : 0 < ∑ i, (center w i) ^ 2) :
    ∑ i, (y i - fwlIntercept y w d - fwlTreatment y w d * w i -
      fwlExposure y w d * d i) * w i = 0 := by
  simp_rw [fwl_residual_eq]
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_residualize_mul_treatment y w hw,
    sum_residualize_mul_treatment d w hw, mul_zero, sub_self]

/-- With both positive variation conditions, the proposed errors are orthogonal
to exposure as well. These normal equations are derived, not assumed. -/
theorem fwl_normal_exposure (y w d : Fin n → ℝ)
    (hw : 0 < ∑ i, (center w i) ^ 2)
    (hd : 0 < ∑ i, (residualize d w i) ^ 2) :
    ∑ i, (y i - fwlIntercept y w d - fwlTreatment y w d * w i -
      fwlExposure y w d * d i) * d i = 0 := by
  have hcross : ∑ i, residualize y w i * d i = ∑ i, residualize d w i * y i := by
    rw [← sum_residualize_mul_residualize y d w hw]
    calc
      ∑ i, residualize y w i * residualize d w i =
          ∑ i, residualize d w i * residualize y w i := by
        apply Finset.sum_congr rfl
        intro i _
        exact mul_comm _ _
      _ = ∑ i, residualize d w i * y i := sum_residualize_mul_residualize d y w hw
  simp_rw [fwl_residual_eq]
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_residualize_mul_exposure d w hw, hcross, fwlExposure]
  rw [div_mul_cancel₀ _ (ne_of_gt hd), sub_self]

/-- Positive treatment and residual exposure variation make the three original
regressors linearly independent, stated directly as uniqueness of coefficients. -/
theorem regression_coefficients_eq_zero (w d : Fin n → ℝ)
    (hw : 0 < ∑ i, (center w i) ^ 2)
    (hd : 0 < ∑ i, (residualize d w i) ^ 2)
    (a t h : ℝ) (hfit : ∀ i, a + t * w i + h * d i = 0) :
    a = 0 ∧ t = 0 ∧ h = 0 := by
  have hh : h = 0 := by
    have hsum : h * (∑ i, (residualize d w i) ^ 2) = 0 := by
      calc
        h * (∑ i, (residualize d w i) ^ 2) =
            ∑ i, residualize d w i * (a + t * w i + h * d i) := by
          simp only [mul_add, Finset.sum_add_distrib]
          simp_rw [mul_left_comm (residualize d w _) t,
            mul_left_comm (residualize d w _) h]
          rw [← Finset.sum_mul, sum_residualize, zero_mul,
            ← Finset.mul_sum, sum_residualize_mul_treatment d w hw, mul_zero,
            ← Finset.mul_sum, sum_residualize_mul_exposure d w hw, zero_add, zero_add]
        _ = 0 := by simp only [hfit, mul_zero, Finset.sum_const_zero]
    exact (mul_eq_zero.mp hsum).resolve_right (ne_of_gt hd)
  have hww : ∑ i, center w i * w i = ∑ i, (center w i) ^ 2 := by
    calc
      ∑ i, center w i * w i =
          ∑ i, ((center w i) ^ 2 + sampleMean w * center w i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [center]
        ring
      _ = ∑ i, (center w i) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_center, mul_zero, add_zero]
  have ht : t = 0 := by
    have hsum : t * (∑ i, (center w i) ^ 2) = 0 := by
      calc
        t * (∑ i, (center w i) ^ 2) = ∑ i, center w i * (a + t * w i + h * d i) := by
          simp only [hh, zero_mul, add_zero, mul_add, Finset.sum_add_distrib]
          simp_rw [mul_left_comm (center w _) t]
          rw [← Finset.sum_mul, sum_center, zero_mul, ← Finset.mul_sum, hww, zero_add]
        _ = 0 := by simp only [hfit, mul_zero, Finset.sum_const_zero]
    exact (mul_eq_zero.mp hsum).resolve_right (ne_of_gt hw)
  have hn : 0 < n := Nat.pos_of_ne_zero (by
    intro hn
    subst n
    simp at hw)
  have ha := hfit ⟨0, hn⟩
  simp only [ht, hh, zero_mul, add_zero] at ha
  exact ⟨ha, ht, hh⟩

/-- The explicit FWL triple globally minimizes the original sum of squared errors. -/
theorem fwl_minimizes (y w d : Fin n → ℝ)
    (hw : 0 < ∑ i, (center w i) ^ 2)
    (hd : 0 < ∑ i, (residualize d w i) ^ 2) (a t h : ℝ) :
    regressionLoss y w d (fwlIntercept y w d) (fwlTreatment y w d) (fwlExposure y w d) ≤
      regressionLoss y w d a t h :=
  regressionLoss_min_of_normal y w d _ _ _ (fwl_normal_sum y w d)
    (fwl_normal_treatment y w d hw) (fwl_normal_exposure y w d hw hd) a t h

/-- A competing triple attains the FWL loss exactly when all three coefficients agree. -/
theorem fwl_loss_eq_iff (y w d : Fin n → ℝ)
    (hw : 0 < ∑ i, (center w i) ^ 2)
    (hd : 0 < ∑ i, (residualize d w i) ^ 2) (a t h : ℝ) :
    regressionLoss y w d a t h =
        regressionLoss y w d (fwlIntercept y w d) (fwlTreatment y w d) (fwlExposure y w d) ↔
      a = fwlIntercept y w d ∧ t = fwlTreatment y w d ∧ h = fwlExposure y w d := by
  rw [regressionLoss_eq_iff_of_normal y w d _ _ _ (fwl_normal_sum y w d)
    (fwl_normal_treatment y w d hw) (fwl_normal_exposure y w d hw hd)]
  constructor
  · intro hfit
    obtain ⟨ha, ht, hh⟩ := regression_coefficients_eq_zero w d hw hd
      (a - fwlIntercept y w d) (t - fwlTreatment y w d) (h - fwlExposure y w d) hfit
    exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp ht, sub_eq_zero.mp hh⟩
  · rintro ⟨rfl, rfl, rfl⟩ i
    simp only [sub_self, zero_mul, add_zero]

/-- A triple is a global least-squares minimizer if and only if it is the explicit
FWL triple. This gives both attainment and uniqueness without an assumed argmin. -/
theorem fwl_minimizer_iff (y w d : Fin n → ℝ)
    (hw : 0 < ∑ i, (center w i) ^ 2)
    (hd : 0 < ∑ i, (residualize d w i) ^ 2) (a t h : ℝ) :
    (∀ a' t' h', regressionLoss y w d a t h ≤ regressionLoss y w d a' t' h') ↔
      a = fwlIntercept y w d ∧ t = fwlTreatment y w d ∧ h = fwlExposure y w d := by
  constructor
  · intro hmin
    apply (fwl_loss_eq_iff y w d hw hd a t h).mp
    exact le_antisymm (hmin _ _ _) (fwl_minimizes y w d hw hd a t h)
  · rintro ⟨rfl, rfl, rfl⟩
    exact fwl_minimizes y w d hw hd

/-- The exposure coordinates of joint least-squares minimizers consist exactly
of the FWL ratio. The joint argmin represents the paper's estimator at full rank. -/
theorem fwl_exposure_iff (y w d : Fin n → ℝ)
    (hw : 0 < ∑ i, (center w i) ^ 2)
    (hd : 0 < ∑ i, (residualize d w i) ^ 2) (h : ℝ) :
    (∃ a t, ∀ a' t' h', regressionLoss y w d a t h ≤ regressionLoss y w d a' t' h') ↔
      h = fwlExposure y w d := by
  constructor
  · rintro ⟨a, t, hmin⟩
    exact ((fwl_minimizer_iff y w d hw hd a t h).mp hmin).2.2
  · intro hh
    subst h
    exact ⟨fwlIntercept y w d, fwlTreatment y w d, fwl_minimizes y w d hw hd⟩

end ELU
