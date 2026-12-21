/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# A principal submatrix after deleting at most one coordinate

When a matrix has constant row and column sums and diagonal one,
the total sum still has a closed form after any single deletion.
-/

@[expose] public section
open Finset
namespace ELU

variable {I J : Type*} [Fintype I] [Fintype J] (f : I ↪ J)
  {A : Matrix J J ℝ} {a : ℝ}

theorem principal_row_le (hn : ∀ i j, 0 ≤ A i j) (i : I) :
    (∑ k, A (f i) (f k)) ≤ ∑ j, A (f i) j := by
  rw [← sum_map univ f (A (f i))]
  exact sum_le_univ_sum_of_nonneg (hn _)

theorem principal_sparse_le [DecidableEq I] [DecidableEq J] (A : Matrix J J ℝ) (i : I) :
    #{k | k ≠ i ∧ A (f i) (f k) ≠ 0} ≤ #{j | j ≠ f i ∧ A (f i) j ≠ 0} := by
  refine card_le_card_of_injOn f ?_ f.injective.injOn
  intro k hk
  obtain ⟨_, hki, h⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨mem_univ _, f.injective.ne hki, h⟩

theorem principal_total_one_deletion (hn : Fintype.card J ≤ Fintype.card I + 1)
    (hd : ∀ j, A j j = 1) (hr : ∀ j, ∑ k, A j k = a) (hc : ∀ k, ∑ j, A j k = a) :
    ∑ i, ∑ k, A (f i) (f k) =
      (Fintype.card I : ℝ) + (2 * Fintype.card I - Fintype.card J) * (a - 1) := by
  classical
  let s := univ.map f
  have hs : s.card = Fintype.card I := by simp [s]
  have hi := Fintype.card_le_of_injective f f.injective
  have ht : sᶜ.card ≤ 1 := by rw [card_compl, hs]; omega
  have hcol (k : J) (hk : k ∈ sᶜ) : ∑ j ∈ s, A j k = a - 1 := by
    have hh := sum_add_sum_compl s (fun j ↦ A j k)
    have he : ∑ j ∈ sᶜ, A j k = 1 := by
      rw [sum_eq_single_of_mem k hk, hd]
      exact fun j hj hjk ↦ False.elim (hjk (card_le_one_iff.mp ht hj hk))
    rw [he, hc] at hh
    exact eq_sub_of_add_eq hh
  have he (j : J) : ∑ k ∈ s, A j k = a - ∑ k ∈ sᶜ, A j k :=
    eq_sub_of_add_eq ((sum_add_sum_compl s _).trans (hr j))
  calc
    _ = ∑ j ∈ s, ∑ k ∈ s, A j k := by simp only [s, sum_map]
    _ = ∑ _j ∈ s, a - ∑ j ∈ s, ∑ k ∈ sᶜ, A j k := by
      simp only [he, sum_sub_distrib]
    _ = _ := by
      rw [sum_comm (f := fun j k ↦ A j k), sum_congr rfl hcol]
      simp only [sum_const, nsmul_eq_mul, hs, card_compl, Nat.cast_sub hi]
      ring

end ELU
