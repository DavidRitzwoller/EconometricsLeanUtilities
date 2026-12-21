/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Greatest optimizers on finite ordered sets

The largest index resolves ties for maximization and minimization.
The characterization by strict inequalities at larger indices
will also give measurability for random scores.
-/

@[expose] public section
open Finset
namespace ELU

variable {I : Type*} [Fintype I] [Nonempty I] [LinearOrder I]

noncomputable def maximizers (f : I → ℝ) := univ.filter fun i ↦ ∀ j, f j ≤ f i

omit [LinearOrder I] in
theorem maximizers_nonempty (f : I → ℝ) : (maximizers f).Nonempty := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image f univ_nonempty
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, fun j ↦ hi j (mem_univ _)⟩⟩

noncomputable def lastMax (f : I → ℝ) : I := (maximizers f).max' (maximizers_nonempty f)

noncomputable def lastMin (f : I → ℝ) : I := lastMax fun j ↦ -f j

theorem le_lastMax_value (f : I → ℝ) (i : I) : f i ≤ f (lastMax f) :=
  (mem_filter.mp ((maximizers f).max'_mem (maximizers_nonempty f))).2 i

theorem le_lastMax_of_ge (f : I → ℝ) (i : I) (hi : ∀ j, f j ≤ f i) :
    i ≤ lastMax f :=
  le_max' _ i (mem_filter.mpr ⟨mem_univ _, hi⟩)

theorem lastMax_eq_iff (f : I → ℝ) (i : I) :
    lastMax f = i ↔ (∀ j, f j ≤ f i) ∧ ∀ j, i < j → f j < f i := by
  constructor
  · rintro rfl
    refine ⟨le_lastMax_value _, fun j hj ↦ lt_of_not_ge fun h ↦ ?_⟩
    exact hj.not_ge (le_lastMax_of_ge f j fun k ↦ (le_lastMax_value f k).trans h)
  · rintro ⟨hi,hs⟩
    exact le_antisymm (le_of_not_gt fun h ↦ (hs _ h).not_ge (le_lastMax_value f i))
      (le_lastMax_of_ge f i hi)

theorem lastMin_value_le (f : I → ℝ) (i : I) : f (lastMin f) ≤ f i :=
  neg_le_neg_iff.mp (le_lastMax_value (fun j ↦ -f j) i)

theorem lastMin_eq_iff (f : I → ℝ) (i : I) :
    lastMin f = i ↔ (∀ j, f i ≤ f j) ∧ ∀ j, i < j → f i < f j := by
  simp only [lastMin, lastMax_eq_iff, neg_le_neg_iff, neg_lt_neg_iff]

end ELU
