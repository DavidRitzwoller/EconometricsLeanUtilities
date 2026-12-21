/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform bound for a squared logarithm

Split according to whether the logarithm of the reciprocal exceeds the dimension.
In the larger range monotonicity of the logarithm divided by the square
root gives an exponentially small upper bound.
-/

@[expose] public section
open Real Filter
namespace ELU

variable {v a d : ℝ}

/-- In the range where the log inverse is at least the dimension,
the product is bounded by its value at the splitting point for power one. -/
theorem rpow_log_sq_le_exp (hv : 0 < v) (ha : 1 ≤ a) (hd : 2 ≤ d)
    (hl : d ≤ log v⁻¹) :
    v ^ a * log v⁻¹ ^ 2 ≤ d ^ 2 * exp (-d) := by
  have h0 : 0 ≤ log v⁻¹ := by linarith
  have h1 : v ≤ 1 := by
    rw [log_inv] at h0
    exact (log_le_iff_le_exp hv).mp (neg_nonneg.mp h0) |>.trans_eq exp_zero
  have hv' : v ^ a ≤ v := (rpow_le_rpow_of_exponent_ge hv h1 ha).trans_eq (rpow_one v)
  have hx := (le_log_iff_exp_le (inv_pos.mpr hv)).mp hl
  have hy := exp_le_exp.mpr hd
  have he : log v⁻¹ / √v⁻¹ ≤ log (exp d) / √(exp d) :=
    log_div_sqrt_antitoneOn hy (hy.trans hx) hx
  have hs := pow_le_pow_left₀ (div_nonneg h0 (sqrt_nonneg _)) he 2
  rw [div_pow, div_pow, sq_sqrt (by positivity), sq_sqrt (exp_pos _).le, log_exp,
    div_inv_eq_mul, mul_comm, div_eq_mul_inv, ← exp_neg] at hs
  exact (mul_le_mul_of_nonneg_right hv' (sq_nonneg _)).trans hs

/-- For all sufficiently large real dimensions, one upper bound applies
simultaneously at every baseline in (0,1] and every power at least one. -/
theorem eventually_rpow_log_sq_le :
    ∀ᶠ d : ℝ in atTop, ∀ {v a : ℝ}, 0 < v → v ≤ 1 → 1 ≤ a →
      v ^ a * log v⁻¹ ^ 2 ≤ d * v ^ a * log v⁻¹ + 1 / √d := by
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).eventually (gt_mem_nhds zero_lt_one)]
      with d hd he v a hv hv' ha
  have hd' : 0 < d := by linarith
  have hl : 0 ≤ log v⁻¹ := by rw [log_inv]; exact neg_nonneg.mpr (log_nonpos hv.le hv')
  rcases le_total (log v⁻¹) d with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc
      _ = log v⁻¹ * (v ^ a * log v⁻¹) := by ring
      _ ≤ d * (v ^ a * log v⁻¹) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := (mul_assoc ..).symm
  · refine le_add_of_nonneg_of_le (by positivity) ((rpow_log_sq_le_exp hv ha hd h).trans ?_)
    rw [le_div_iff₀ (sqrt_pos.mpr hd')]
    have hs : √d ≤ d := sqrt_le_self_iff.mpr (Or.inr (by linarith))
    exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ d ^ 2 * exp (-d))).trans
      (by convert he.le using 1; ring)

end ELU
