/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic upper bound on the variance divergence
-/

@[expose] public section
open Real Set
namespace ELU

variable {x y : ℝ}

/-- Difference between the quadratic majorant and the logarithmic gap. -/
noncomputable def logVarianceGap (x : ℝ) : ℝ := (x - 1) ^ 2 - (x - 1 - log x)

theorem logVarianceGap_deriv (hx : 0 < x) :
    HasDerivAt logVarianceGap ((2 * x - 1) * (x - 1) / x) x := by
  have h := (hasDerivAt_id' x).sub_const 1
  convert (h.pow 2).sub (h.sub (hasDerivAt_log hx.ne')) using 1
  · rfl
  norm_num
  field_simp

theorem logVarianceGap_chord (hx : 0 < x) (hy : x ≤ y) :
    ∃ z ∈ Icc x y, logVarianceGap y - logVarianceGap x =
      (2 * z - 1) * (z - 1) / z * (y - x) := by
  rcases hy.eq_or_lt with h | h
  · subst y
    exact ⟨x, left_mem_Icc.mpr le_rfl, by simp⟩
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope logVarianceGap
    (fun z ↦ (2 * z - 1) * (z - 1) / z) h
    (fun _ ht ↦ (logVarianceGap_deriv (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun _ ht ↦ logVarianceGap_deriv (hx.trans ht.1))
  exact ⟨z,Ioo_subset_Icc_self hz,((eq_div_iff (sub_pos.mpr h).ne').mp he).symm⟩

/-- The cutoff used in the upper bound with constant 3/2. -/
theorem variance_divergence_le_square (hx : 1 / 3 ≤ x) :
    x - 1 - log x ≤ (x - 1) ^ 2 := by
  apply sub_nonneg.mp
  change 0 ≤ logVarianceGap x
  have h1 : logVarianceGap 1 = 0 := by norm_num [logVarianceGap]
  have hx0 : 0 < x := by linarith
  by_cases hu : 1 ≤ x
  · obtain ⟨z,hz,he⟩ := logVarianceGap_chord one_pos hu
    have h := mul_nonneg (div_nonneg (mul_nonneg (by linarith [hz.1] : 0 ≤ 2 * z - 1)
      (sub_nonneg.mpr hz.1)) (zero_le_one.trans hz.1)) (sub_nonneg.mpr hu)
    linarith only [h, he, h1]
  by_cases hl : 1 / 2 ≤ x
  · obtain ⟨z,hz,he⟩ := logVarianceGap_chord hx0 (le_of_not_ge hu)
    have h := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith [hz.1] : 0 ≤ 2 * z - 1)
        (sub_nonpos.mpr hz.2)) (hx0.le.trans hz.1)) (sub_nonneg.mpr (le_of_not_ge hu))
    linarith only [h, he, h1]
  obtain ⟨z,hz,he⟩ := logVarianceGap_chord (by norm_num : (0 : ℝ) < 1 / 3) hx
  have h := mul_nonneg (div_nonneg (mul_nonneg_of_nonpos_of_nonpos
    (by linarith [hz.2] : 2 * z - 1 ≤ 0) (by linarith [hz.2] : z - 1 ≤ 0))
    (by linarith [hz.1] : 0 ≤ z)) (sub_nonneg.mpr hx)
  have ht : 0 ≤ logVarianceGap (1 / 3) := by
    rw [logVarianceGap, one_div, log_inv]
    linarith [Real.log_three_lt_d9]
  linarith only [h, he, ht]

end ELU
