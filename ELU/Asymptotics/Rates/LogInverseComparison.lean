/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparisons for logs of inverse scales

Control a small variance using upper and lower envelopes. The upper
envelope bounds the square times the log of its inverse. The lower envelope
controls the log of the inverse alone.
-/

@[expose] public section
open Real Filter Topology
namespace ELU

theorem sq_log_inv_le {v w : ℝ} (hv : 0 < v) (hvw : v ≤ w) (hw : exp 1 ≤ w⁻¹) :
    v ^ 2 * log v⁻¹ ≤ w ^ 2 * log w⁻¹ := by
  have hi := one_div_le_one_div_of_le hv hvw
  simp only [one_div] at hi
  have h : log v⁻¹ / v⁻¹ ≤ log w⁻¹ / w⁻¹ :=
    log_div_self_antitoneOn hw (hw.trans hi) hi
  have hl := log_nonneg ((one_le_exp_iff.mpr zero_le_one).trans hw)
  rw [div_inv_eq_mul, div_inv_eq_mul] at h
  have hw' := hv.trans_le hvw
  calc
    _ = v * (log v⁻¹ * v) := by ring
    _ ≤ w * (log w⁻¹ * w) := mul_le_mul_of_nonneg_left h hv.le |>.trans
      (mul_le_mul_of_nonneg_right hvw (by positivity))
    _ = _ := by ring

theorem log_inv_le_two_log {v n c : ℝ} (hc : 0 < c) (hn : c⁻¹ ≤ n) (hv : c / n ≤ v) :
    log v⁻¹ ≤ 2 * log n := by
  have hn' := lt_of_lt_of_le (inv_pos.mpr hc) hn
  have hp := lt_of_lt_of_le (div_pos hc hn') hv
  have h : v⁻¹ ≤ n ^ 2 := by
    refine (inv_anti₀ (div_pos hc hn') hv).trans ?_
    rw [inv_div, div_eq_mul_inv, sq]
    gcongr
  simpa only [log_pow, Nat.cast_ofNat] using log_le_log (inv_pos.mpr hp) h

variable {T : Type*} {l : Filter T} {v w a : T → ℝ}

theorem tendsto_sq_log_inv_of_le (hv : ∀ᶠ i in l, 0 < v i)
    (hvw : ∀ᶠ i in l, v i ≤ w i) (hw : Tendsto w l (𝓝 0))
    (ha : ∀ᶠ i in l, 0 ≤ a i)
    (hr : Tendsto (fun i ↦ a i * w i ^ 2 * log (w i)⁻¹) l (𝓝 0)) :
    Tendsto (fun i ↦ a i * v i ^ 2 * log (v i)⁻¹) l (𝓝 0) := by
  have hi : Tendsto (fun i ↦ (w i)⁻¹) l atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hw, (hv.and hvw).mono fun _ h ↦ h.1.trans_le h.2⟩)
  have he := hi.eventually (eventually_ge_atTop (exp 1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
  · filter_upwards [hv, hvw, he, ha] with i hp h h₁ ha'
    have hx := (one_le_exp_iff.mpr zero_le_one).trans
      (h₁.trans (inv_anti₀ hp h))
    exact mul_nonneg (by positivity) (log_nonneg hx)
  · filter_upwards [hv, hvw, he, ha] with i hp h h₁ ha'
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sq_log_inv_le hp h h₁) ha'

end ELU
