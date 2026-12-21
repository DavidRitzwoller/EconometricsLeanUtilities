/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.CharacteristicFunctions.ArraySlopeBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic transform changes at two covariance endpoints
-/

@[expose] public section
open Matrix Finset Set
namespace ELU

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  {S T B H : Matrix I I ℝ} {A : J → Matrix I I ℝ} {p r e K R w : ℝ}

/-- Both endpoints may be singular and may have different kernels. -/
def InCovBall (B : Matrix I I ℝ) (r : ℝ) (S : Matrix I I ℝ) : Prop :=
  S.PosSemidef ∧ ∀ i j, |S i j - B i j| ≤ r

omit [Fintype I] [DecidableEq I] in
theorem inCovBall_self (hb : B.PosSemidef) (hr : 0 ≤ r) : InCovBall B r B :=
  ⟨hb, fun _ _ ↦ by simpa using hr⟩

omit [Fintype I] [DecidableEq I] in
theorem InCovBall.segment (hs : InCovBall B r S) (ht : InCovBall B r T)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : InCovBall B r (S + v • (T - S)) := by
  have h₀ := sub_nonneg.mpr hv.2
  refine ⟨?_, fun i j ↦ ?_⟩
  · rw [show S + v • (T - S) = (1 - v) • S + v • T by
      rw [sub_smul, one_smul, smul_sub]; abel]
    exact (hs.1.smul h₀).add (ht.1.smul hv.1)
  · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    rw [show S i j + v * (T i j - S i j) - B i j =
      (1 - v) * (S i j - B i j) + v * (T i j - B i j) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h₀, abs_of_nonneg hv.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hs.2 i j) h₀)
      (mul_le_mul_of_nonneg_left (ht.2 i j) hv.1)).trans_eq (by ring)

/-- The linear coefficient acts on a covariance displacement. -/
noncomputable def arrayLinear (A : J → Matrix I I ℝ) (S : Matrix I I ℝ) :
    Matrix I I ℝ →ₗ[ℝ] ℂ := arrayPhi A S • arraySlope A S

theorem ArrayScale.linear_change (h : ArrayScale A p R K) (hb : B.PosSemidef)
    (hr : 0 ≤ r) (hd : ∀ M, InCovBall B r M → TransformBound A M w)
    (hs : InCovBall B r S) (he : 0 ≤ e) (hh : ∀ i j, |H i j| ≤ e) :
    ‖arrayLinear A S H - arrayLinear A B H‖ ≤
      2 * (Fintype.card J * K * r) * (Fintype.card J * K * e) * w := by
  have hb' := inCovBall_self hb hr
  have hb0 := hd _ hb'
  have hs0 := hd _ hs
  have hK := h.scale.pos
  have hw := (norm_nonneg _).trans hb0.decay
  have hl := h.lipschitz (fun _ hv ↦ hd _ (hb'.segment hs hv)) hr hs.2
  rw [add_sub_cancel] at hl
  have ht := h.slope_change hs0 hb0 hr hs.2 he hh
  simp only [arrayLinear, LinearMap.smul_apply, smul_eq_mul]
  rw [show arrayPhi A S * arraySlope A S H - arrayPhi A B * arraySlope A B H =
    (arrayPhi A S - arrayPhi A B) * arraySlope A S H +
    arrayPhi A B * (arraySlope A S H - arraySlope A B H) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact (add_le_add (mul_le_mul hl (h.slope hs0 he hh) (norm_nonneg _) (by positivity))
    (mul_le_mul hb0.decay ht (norm_nonneg _) hw)).trans_eq (by ring)

/-- Taylor bound using the same reference point for any two endpoints. -/
theorem ArrayScale.taylor (h : ArrayScale A p R K) (hb : B.PosSemidef)
    (hr : 0 ≤ r) (hd : ∀ M, InCovBall B r M → TransformBound A M w)
    (hs : InCovBall B r S) (ht : InCovBall B r T) (he : 0 ≤ e)
    (hh : ∀ i j, |T i j - S i j| ≤ e) :
    ‖arrayPhi A T - arrayPhi A S - arrayLinear A B (T - S)‖ ≤
      2 * (Fintype.card J * K * r) * (Fintype.card J * K * e) * w := by
  let H := T - S
  have hf (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun t ↦ arrayPhi A (S + t • H) - t • arrayLinear A B H)
        (arrayLinear A (S + v • H) H - arrayLinear A B H) (Icc 0 1) v := by
    have h₁ := arrayPhi_deriv h.hermitian (S := S) (H := H)
      (fun _ hu ↦ (hs.segment ht hu).1) hv
    have h₂ := ((hasDerivAt_id' v).smul_const (arrayLinear A B H)).hasDerivWithinAt
      (s := Icc (0 : ℝ) 1)
    simpa only [one_smul, arrayLinear, LinearMap.smul_apply, smul_eq_mul, mul_comm] using
      h₁.fun_sub h₂
  have hu := norm_image_sub_le_of_norm_deriv_le_segment_01' hf
    (fun v hv ↦ h.linear_change hb hr hd (hs.segment ht (Ico_subset_Icc_self hv)) he
      (H := H) hh)
  rw [one_smul, one_smul, zero_smul, zero_smul, add_zero, sub_zero,
    show S + H = T from add_sub_cancel _ _, sub_right_comm] at hu
  exact hu

end ELU
