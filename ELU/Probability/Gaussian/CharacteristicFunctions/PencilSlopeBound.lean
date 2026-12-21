/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.CharacteristicFunctions.QuadraticPencil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entry bounds for the relative determinant derivative
-/

@[expose] public section
open Matrix Finset
namespace ELU

theorem norm_inv_change {z w : ℂ} (hz : 1 ≤ ‖z‖) (hw : 1 ≤ ‖w‖) :
    ‖z⁻¹ - w⁻¹‖ ≤ ‖z - w‖ := by
  have h1 := norm_pos_iff.mp (zero_lt_one.trans_le hz)
  have h2 := norm_pos_iff.mp (zero_lt_one.trans_le hw)
  rw [inv_sub_inv h1 h2, norm_div, norm_mul, norm_sub_rev w z]
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hz hw)

variable {I : Type*} [Fintype I] [DecidableEq I] {S T H A : Matrix I I ℝ}
  {K e r p R : ℝ}

/-- The entry bound R for the pencil and K for the relative derivative
apply to all covariance entries of absolute value at most two. -/
structure PencilScale (I : Type*) [Fintype I] [DecidableEq I] (p R K : ℝ) : Prop where
  nonneg : 0 ≤ p
  size : 1 + 2 * Fintype.card I * p * 2 ≤ R
  det : detFactor I R * (2 * Fintype.card I * p) ≤ K
  rows : Fintype.card I * (2 * Fintype.card I * p) ≤ K

theorem PencilScale.one (h : PencilScale I p R K) : 1 ≤ R :=
  (le_add_of_nonneg_right (by have := h.nonneg; positivity)).trans h.size

theorem PencilScale.pos (h : PencilScale I p R K) : 0 ≤ K := by
  have := h.nonneg
  exact le_trans (by positivity) h.rows

theorem PencilScale.bound (h : PencilScale I p R K) (ha : ∀ i j, |A i j| ≤ p)
    (hs : ∀ i j, |S i j| ≤ 2) (i j : I) : ‖quadraticPencil S A i j‖ ≤ R := by
  have he : ‖(1 : Matrix I I ℂ) i j‖ ≤ 1 := by
    rw [Matrix.one_apply]
    split <;> norm_num
  rw [quadraticPencil, Matrix.add_apply]
  exact (norm_add_le _ _).trans ((add_le_add he (pencilPart_bound ha hs i j)).trans h.size)

theorem PencilScale.slope (h : PencilScale I p R K) (ha : ∀ i j, |A i j| ≤ p)
    (hs : ∀ i j, |S i j| ≤ 2) (hd : 1 ≤ ‖quadraticDet S A‖)
    (he : 0 ≤ e) (hh : ∀ i j, |H i j| ≤ e) : ‖pencilSlope S A H‖ ≤ K * e := by
  have hb := detSlope_le h.one (h.bound ha hs) (pencilPart_bound ha hh)
  rw [← mul_assoc] at hb
  rw [pencilSlope_apply, norm_mul, norm_inv]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hd)).trans
    (hb.trans (mul_le_mul_of_nonneg_right h.det he))

theorem PencilScale.change (h : PencilScale I p R K) (ha : ∀ i j, |A i j| ≤ p)
    (hs : ∀ i j, |S i j| ≤ 2) (ht : ∀ i j, |T i j| ≤ 2)
    (hs' : 1 ≤ ‖quadraticDet S A‖) (ht' : 1 ≤ ‖quadraticDet T A‖)
    (hr : 0 ≤ r) (hd : ∀ i j, |S i j - T i j| ≤ r)
    (he : 0 ≤ e) (hh : ∀ i j, |H i j| ≤ e) :
    ‖pencilSlope S A H - pencilSlope T A H‖ ≤ 2 * (K * r) * (K * e) := by
  have hp := h.nonneg
  have hk := h.pos
  have hu (i j : I) : ‖quadraticPencil S A i j - quadraticPencil T A i j‖ ≤
      2 * Fintype.card I * p * r := by
    rw [← Matrix.sub_apply, quadraticPencil_sub]
    exact pencilPart_bound ha (H := S - T) hd i j
  have ht0 : 0 ≤ 2 * Fintype.card I * p * r := by positivity
  have h1 := det_change_le h.one ht0 (h.bound ha hs) (h.bound ha ht) hu
  rw [quadraticPencil_det, quadraticPencil_det, ← mul_assoc] at h1
  have h2 := detSlope_le h.one (h.bound ha ht) (pencilPart_bound ha hh)
  rw [← mul_assoc] at h2
  have h3 := detSlope_change_le h.one ht0 (h.bound ha hs) (h.bound ha ht) hu
    (pencilPart_bound ha hh)
  let D (U : Matrix I I ℝ) := detSlope (quadraticPencil U A) (pencilPart A H)
  have h4 : ‖D S - D T‖ ≤ K * r * (K * e) := by
    refine h3.trans (le_trans (le_of_eq ?_) (mul_le_mul
      (mul_le_mul_of_nonneg_right h.rows hr) (mul_le_mul_of_nonneg_right h.det he)
      (by have := h.one; unfold detFactor; positivity) (by positivity)))
    ring
  have h5 := (norm_inv_change hs' ht').trans (h1.trans (mul_le_mul_of_nonneg_right h.det hr))
  have h6 := h2.trans (mul_le_mul_of_nonneg_right h.det he)
  rw [pencilSlope_apply, pencilSlope_apply]
  change ‖_ * D S - _ * D T‖ ≤ _
  rw [show (quadraticDet S A)⁻¹ * D S - (quadraticDet T A)⁻¹ * D T =
      (quadraticDet S A)⁻¹ * (D S - D T) +
      ((quadraticDet S A)⁻¹ - (quadraticDet T A)⁻¹) * D T by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_inv, mul_assoc 2, two_mul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ hs')).trans h4) (mul_le_mul h5 h6 (norm_nonneg _) (by positivity))

end ELU
