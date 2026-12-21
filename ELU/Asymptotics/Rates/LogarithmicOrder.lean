/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integer orders growing logarithmically

Control the exponential remainder and the polynomial cost of the
same order, including the rounding error.
-/

@[expose] public section
open Real Filter Topology
namespace ELU

noncomputable def logOrder (C : ℝ) (s : ℕ) : ℕ := ⌈C * log (2 + s)⌉₊

variable {C : ℝ} {s : ℕ}

theorem logOrder_pos (hc : 0 < C) (s : ℕ) : 0 < logOrder C s := by
  have hs : (1 : ℝ) < 2 + s := by linarith [(Nat.cast_nonneg (α := ℝ) s)]
  exact Nat.ceil_pos.mpr (mul_pos hc (log_pos hs))

theorem logOrder_le (hc : 0 < C) (hs : 2 ≤ s) (hl : 1 ≤ log s) :
    (logOrder C s : ℝ) ≤ (2 * C + 1) * log s := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hp : 0 < log (2 + s) := log_pos (by linarith)
  have h := log_le_log (by positivity : 0 < 2 + (s : ℝ))
    (show 2 + (s : ℝ) ≤ s ^ 2 by nlinarith)
  rw [log_pow, Nat.cast_ofNat] at h
  unfold logOrder
  linarith only [hl, mul_le_mul_of_nonneg_left h hc.le,
    Nat.ceil_lt_add_one (mul_pos hc hp).le]

theorem logOrder_tail (hc : 2 / log 2 < C) (hs : 0 < s) :
    (s : ℝ) * (1 / 2 : ℝ) ^ logOrder C s ≤ 1 / s := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h : 2 ≤ C * log 2 := ((div_lt_iff₀ h₂).mp hc).le
  have hs' : 0 < (s : ℝ) := by positivity
  have he : (s : ℝ) ^ 2 ≤ 2 ^ logOrder C s := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow, Nat.cast_ofNat]
    have hx : 0 < log (2 + s) := log_pos (by linarith)
    unfold logOrder
    nlinarith only [log_le_log hs' (show (s : ℝ) ≤ 2 + s by linarith),
      mul_le_mul_of_nonneg_right h hx.le,
      mul_le_mul_of_nonneg_right (Nat.le_ceil (C * log (2 + s))) h₂.le]
  rw [div_pow, one_pow]
  field_simp
  exact he

theorem tendsto_logOrder_tail (hc : 2 / log 2 < C) :
    Tendsto (fun s : ℕ ↦ (s : ℝ) * (1 / 2 : ℝ) ^ logOrder C s) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))) ?_ ?_
  · exact Eventually.of_forall fun _ ↦ by positivity
  · exact (eventually_gt_atTop 0).mono fun s hs ↦ logOrder_tail hc hs

theorem tendsto_logOrder_pow_div (hc : 0 < C) (k : ℕ) :
    Tendsto (fun s : ℕ ↦ (logOrder C s : ℝ) ^ k / s) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ ↦ log x ^ k / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (k : ℝ) zero_lt_one).tendsto_div_nhds_zero
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((2 * C + 1) ^ k)
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 2, hl.eventually (eventually_ge_atTop 1)] with s hs hl'
  simp only [Function.comp_apply, ← mul_div_assoc, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (logOrder_le hc hs hl') k) (by positivity)

end ELU
