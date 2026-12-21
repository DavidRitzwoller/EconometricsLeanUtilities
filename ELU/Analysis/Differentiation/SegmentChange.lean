/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First and second order bounds along a segment

A bound on a relative derivative controls the ratio of the values at
the endpoints. A uniform derivative bound controls the change anywhere
on the segment. Iterate the latter estimate for a Taylor remainder.
-/

@[expose] public section
open Set Real
namespace ELU

variable {F G H : ℝ → ℝ} {C t : ℝ}

theorem segment_change (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (G t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |G t| ≤ C) (ht : t ∈ Icc (0 : ℝ) 1) :
    |F t - F 0| ≤ C := by
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (f := F) (f' := G)
    (fun x hx ↦ (hd x hx).hasDerivWithinAt)
    (fun x hx ↦ (norm_eq_abs _).trans_le (hb x (Ico_subset_Icc_self hx))) t ht
  rw [Real.norm_eq_abs, sub_zero] at he
  exact he.trans (mul_le_of_le_one_right ((abs_nonneg _).trans (hb t ht)) ht.2)

theorem segment_remainder (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (G t) t)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G (H t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |H t| ≤ C) :
    |F 1 - F 0 - G 0| ≤ C := by
  have hh (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun x ↦ F x - x * G 0) (G t - G 0) t := by
    exact ((hd t ht).sub ((hasDerivAt_id' t).mul_const (G 0))).congr_deriv (by rw [one_mul])
  have hi := segment_change (G := fun x ↦ G x - G 0) hh
    (fun _ ↦ segment_change he hb) (right_mem_Icc.mpr zero_le_one)
  simpa only [one_mul, zero_mul, sub_zero, sub_right_comm (F 1) (G 0)] using hi

theorem segment_relative_change (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (G t) t)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < F t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |G t| ≤ C * F t) (ht : t ∈ Icc (0 : ℝ) 1) :
    F t ≤ F 0 * exp C ∧ F 0 ≤ F t * exp C := by
  have h0 := hp 0 (left_mem_Icc.mpr zero_le_one)
  have hx := hp t ht
  have hlog (x : ℝ) (h : x ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun y ↦ log (F y)) (G x / F x) x := (hd x h).log (hp x h).ne'
  have hbound (x : ℝ) (h : x ∈ Icc (0 : ℝ) 1) : |G x / F x| ≤ C := by
    rw [abs_div, abs_of_pos (hp x h), div_le_iff₀ (hp x h)]
    exact hb x h
  obtain ⟨hl,hr⟩ := abs_le.mp (segment_change (G := fun y ↦ G y / F y) hlog hbound ht)
  constructor
  · rw [← Real.log_le_log_iff hx (by positivity), log_mul h0.ne' (exp_pos _).ne', log_exp]
    linarith
  · rw [← Real.log_le_log_iff h0 (by positivity), log_mul hx.ne' (exp_pos _).ne', log_exp]
    linarith

end ELU
