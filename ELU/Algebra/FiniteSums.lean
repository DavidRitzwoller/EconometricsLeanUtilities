/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Finset.Max

/-! # Telescoping over initial segments of a finite row -/

@[expose] public section
open Finset
namespace ELU

/-- Sum changes of a functional over successive initial segments. -/
theorem initial_segment_telescope {n : ℕ} {G : Type*} [AddCommGroup G]
    (P : Finset (Fin n) → G) :
    (∑ i, (P (Iic i) - P (Iio i))) = P univ - P ∅ := by
  suffices H : ∀ s : Finset (Fin n), (∀ i ∈ s, ∀ j, j < i → j ∈ s) →
      (∑ i ∈ s, (P (Iic i) - P (Iio i))) = P s - P ∅ from
    H univ (fun _ _ _ _ ↦ mem_univ _)
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s hi ih =>
    intro h
    have e : Iio i = s := by
      ext j
      refine ⟨fun hj ↦ ?_,fun hj ↦ mem_Iio.mpr (hi j hj)⟩
      exact (mem_insert.mp (h i (mem_insert_self _ _) j (mem_Iio.mp hj))).resolve_left
        (ne_of_lt (mem_Iio.mp hj))
    have e' : Iic i = insert i s := by
      rw [← e]
      ext j
      simp [le_iff_eq_or_lt]
    rw [sum_insert (fun h ↦ (hi i h).false),e',e,ih]
    · exact sub_add_sub_cancel _ _ _
    · intro j hj l hl
      rw [← e]
      exact mem_Iio.mpr (hl.trans (hi j hj))

end ELU
