/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A scalar Taylor formula with explicit derivatives -/

@[expose] public section
open Set
namespace ELU

/-- Second-order Taylor formula with the three derivatives supplied explicitly.
The closed interval also covers a zero displacement. -/
theorem taylor_cubic_remainder {f g h j : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (h x) x)
    (hh : ∀ x, HasDerivAt h (j x) x) (a b : ℝ) :
    ∃ z ∈ uIcc a b, f b - f a - g a * (b-a) - h a * (b-a)^2 / 2 =
      j z * (b-a)^3 / 6 := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨a, by simp, by ring⟩
  let r := f b - f a - g a * (b-a) - h a * (b-a)^2 / 2
  let P (t : ℝ) := (f t + g t * (b-t) + h t * (b-t)^2 / 2) * (b-a)^3 + r * (b-t)^3
  let Q (t : ℝ) := (b-t)^2 * (j t * (b-a)^3 / 2 - 3*r)
  have hp (t : ℝ) : HasDerivAt P (Q t) t := by
    have ht := (hasDerivAt_id' t).const_sub b
    convert ((((hf t).add ((hg t).mul ht)).add (((hh t).mul (ht.pow 2)).div_const 2)).mul_const
      ((b-a)^3)).add ((ht.pow 3).const_mul r) using 1
    unfold Q
    simp only [Pi.pow_apply]
    ring
  have e : P a = P b := by unfold P r; ring
  have hc : Continuous P := continuous_iff_continuousAt.mpr fun t ↦ (hp t).continuousAt
  have hz : ∃ z ∈ uIcc a b, z ≠ b ∧ Q z = 0 := by
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_zero (f' := Q) hlt hc.continuousOn e
        (fun t _ ↦ hp t)
      exact ⟨z, Icc_subset_uIcc ⟨hz.1.le,hz.2.le⟩, hz.2.ne, he⟩
    · obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_zero (f' := Q) hlt hc.continuousOn e.symm
        (fun t _ ↦ hp t)
      rw [uIcc_comm]
      exact ⟨z, Icc_subset_uIcc ⟨hz.1.le,hz.2.le⟩, hz.1.ne', he⟩
  obtain ⟨z,hz,hne,he⟩ := hz
  refine ⟨z,hz,?_⟩
  have he' := (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hne.symm))
  change r = _
  linarith only [he']

end ELU
