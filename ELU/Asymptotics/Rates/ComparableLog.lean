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
# Logarithms of comparable positive sequences
-/

@[expose] public section
open Real Filter
open scoped Topology
namespace ELU

theorem comparable_log_bounds {u v c C : ℝ} (hu : 0 < u) (hl : 0 < log u⁻¹)
    (hc : 0 < c) (hx : c * u ≤ v) (hy : v ≤ C * u) :
    1 - log C / log u⁻¹ ≤ log v⁻¹ / log u⁻¹ ∧
      log v⁻¹ / log u⁻¹ ≤ 1 - log c / log u⁻¹ := by
  have hv := (mul_pos hc hu).trans_le hx
  have hC : 0 < C := pos_of_mul_pos_left (hv.trans_le hy) hu.le
  have h1 := Real.log_le_log (mul_pos hc hu) hx
  have h2 := Real.log_le_log hv hy
  rw [Real.log_mul hc.ne' hu.ne'] at h1
  rw [Real.log_mul hC.ne' hu.ne'] at h2
  rw [← div_self hl.ne', ← sub_div, ← sub_div, div_le_div_iff_of_pos_right hl,
    div_le_div_iff_of_pos_right hl, Real.log_inv, Real.log_inv]
  constructor <;> linarith

theorem tendsto_log_inv_ratio {T : Type*} {l : Filter T} {u v : T → ℝ} {c C : ℝ}
    (hu : ∀ᶠ t in l, 0 < u t) (hl : Tendsto (fun t ↦ log (u t)⁻¹) l atTop)
    (hc : 0 < c) (hv : ∀ᶠ t in l, c * u t ≤ v t ∧ v t ≤ C * u t) :
    Tendsto (fun t ↦ log (v t)⁻¹ / log (u t)⁻¹) l (𝓝 1) := by
  have h (a : ℝ) : Tendsto (fun t ↦ 1 - log a / log (u t)⁻¹) l (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := log a)).div_atTop hl)
  have h' := (hu.and ((hl.eventually (eventually_gt_atTop 0)).and hv)).mono
    fun _ ht ↦ comparable_log_bounds ht.1 ht.2.1 hc ht.2.2.1 ht.2.2.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (h C) (h c)
    (h'.mono fun _ ht ↦ ht.1) (h'.mono fun _ ht ↦ ht.2)

end ELU
