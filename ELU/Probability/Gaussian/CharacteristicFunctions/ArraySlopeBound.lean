/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.CharacteristicFunctions.ArrayCharacteristic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variation of a product of Gaussian quadratic transforms
-/

@[expose] public section
open Matrix Finset Set
namespace ELU

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  {S T H : Matrix I I ℝ} {A : J → Matrix I I ℝ} {p r e K R w : ℝ}

/-- A common scale for all columns and all points on a covariance segment. -/
structure ArrayScale (A : J → Matrix I I ℝ) (p R K : ℝ) : Prop where
  scale : PencilScale I p R K
  hermitian : ∀ j, (A j).IsHermitian
  bound : ∀ j i l, |A j i l| ≤ p

/-- Local hypotheses at a single point. -/
structure TransformBound (A : J → Matrix I I ℝ) (S : Matrix I I ℝ) (w : ℝ) : Prop where
  psd : S.PosSemidef
  entry : ∀ i j, |S i j| ≤ 2
  decay : ‖arrayPhi A S‖ ≤ w

theorem ArrayScale.slope (h : ArrayScale A p R K) (hs : TransformBound A S w)
    (he : 0 ≤ e) (hh : ∀ i j, |H i j| ≤ e) :
    ‖arraySlope A S H‖ ≤ Fintype.card J * K * e := by
  have hu := complex_sum_le fun j ↦ h.scale.slope (h.bound j) hs.entry
    (quadraticDet_lower hs.psd (h.hermitian j)).2 he hh
  rw [arraySlope_apply, norm_div, norm_neg, Complex.norm_ofNat, mul_assoc]
  exact (div_le_self (norm_nonneg _) (by norm_num)).trans hu

theorem ArrayScale.slope_change (h : ArrayScale A p R K)
    (hs : TransformBound A S w) (ht : TransformBound A T w)
    (hr : 0 ≤ r) (hd : ∀ i j, |S i j - T i j| ≤ r)
    (he : 0 ≤ e) (hh : ∀ i j, |H i j| ≤ e) :
    ‖arraySlope A S H - arraySlope A T H‖ ≤
      (Fintype.card J * K * r) * (Fintype.card J * K * e) := by
  have hu := complex_sum_le fun j ↦ h.scale.change (h.bound j) hs.entry ht.entry
    (quadraticDet_lower hs.psd (h.hermitian j)).2
    (quadraticDet_lower ht.psd (h.hermitian j)).2 hr hd he hh
  have hz (z y : ℂ) : -z - -y = -(z - y) := by ring
  rw [arraySlope_apply, arraySlope_apply, ← sub_div, hz,
    ← sum_sub_distrib, norm_div, norm_neg, Complex.norm_ofNat]
  have hK := h.scale.pos
  have hn : (Fintype.card J : ℝ) ≤ (Fintype.card J : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by decide) _
  exact (div_le_div_of_nonneg_right hu (by norm_num)).trans (by
    linarith only [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ K ^ 2 * r * e)])

theorem ArrayScale.lipschitz (h : ArrayScale A p R K)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, TransformBound A (S + t • H) w)
    (he : 0 ≤ e) (hh : ∀ i j, |H i j| ≤ e) :
    ‖arrayPhi A (S + H) - arrayPhi A S‖ ≤ Fintype.card J * K * e * w := by
  have ht (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    arrayPhi_deriv h.hermitian (fun u hu ↦ (hs u hu).psd) ht
  have hK := h.scale.pos
  have hb := norm_image_sub_le_of_norm_deriv_le_segment_01' ht
    (C := Fintype.card J * K * e * w) (by
      intro t h0
      have hm := hs t (Ico_subset_Icc_self h0)
      rw [norm_mul]
      exact mul_le_mul (h.slope hm he hh) hm.decay (norm_nonneg _) (by positivity))
  simpa only [one_smul, zero_smul, add_zero] using hb

end ELU
