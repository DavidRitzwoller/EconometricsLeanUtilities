/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Gaussian variance divergence under a nonnegative increase
-/

@[expose] public section
open Real Set
namespace ELU

theorem log_gap_nonneg_increase {x : ℝ} (hx : 0 ≤ x) :
    x - log (1 + x) ≤ x ^ 2 / 2 := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp
  let f (z : ℝ) := z ^ 2 / 2 - (z - log (1 + z))
  have hd (z : ℝ) (hz : 0 ≤ z) : HasDerivAt f (z ^ 2 / (1 + z)) z := by
    have ht := hasDerivAt_id' z
    have hp : 0 < 1 + z := by positivity
    convert ((ht.pow 2).div_const 2).sub (ht.sub ((ht.const_add 1).log hp.ne')) using 1
    norm_num
    field_simp
    ring
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f (fun z ↦ z ^ 2 / (1 + z)) h
    (fun _ hu ↦ (hd _ hu.1).continuousAt.continuousWithinAt)
    (fun _ hu ↦ hd _ hu.1.le)
  have hp : 0 < z := hz.1
  have hg : 0 ≤ f x - f 0 :=
    (eq_div_iff (sub_pos.mpr h).ne').mp he ▸
      (show 0 ≤ z ^ 2 / (1 + z) * (x - 0) by rw [sub_zero]; positivity)
  rw [show f 0 = 0 by simp [f], sub_zero] at hg
  exact sub_nonneg.mp hg

end ELU
