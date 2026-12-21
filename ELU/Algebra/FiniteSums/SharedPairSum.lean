/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FiniteSums.QuadPartition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Reduction of a symmetric sum with exactly one common index
-/

@[expose] public section
open Finset
namespace ELU

variable {I : Type*} [Fintype I]

theorem quadAverage_swap_left (f : I → I → I → I → ℝ) :
    quadAverage (fun i j k l ↦ f j i k l) = quadAverage f := by
  unfold quadAverage
  rw [sum_comm]

theorem quadAverage_swap_right (f : I → I → I → I → ℝ) :
    quadAverage (fun i j k l ↦ f i j l k) = quadAverage f := by
  unfold quadAverage
  congr 1
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm

theorem quadAverage_swap_pairs (f : I → I → I → I → ℝ) :
    quadAverage (fun i j k l ↦ f k l i j) = quadAverage f := by
  unfold quadAverage
  have h := sum_comm (s := univ) (t := univ) (f := fun p q : I × I ↦ f q.1 q.2 p.1 p.2)
  simp only [Fintype.sum_prod_type] at h
  rw [h]

/-- The two orderings of each pair account for the factor four. -/
theorem quadPart_threeRows [DecidableEq I] (f : I → I → I → I → ℝ)
    (h1 : ∀ i j k l, f i j k l = f j i k l)
    (h2 : ∀ i j k l, f i j k l = f i j l k) :
    quadPart threeRows f =
      (4 * ∑ i, ∑ j, ∑ l, if i ≠ j ∧ i ≠ l ∧ j ≠ l then f i j i l else 0) /
        (Fintype.card I : ℝ) ^ 4 := by
  classical
  let a (i j k l : I) := if k = i then
    (if i ≠ j ∧ i ≠ l ∧ j ≠ l then f i j k l else 0) else 0
  have he (i j k l : I) : (if threeRows i j k l then f i j k l else 0) =
      (a i j k l + a i j l k) + (a j i k l + a j i l k) := by
    unfold a threeRows sameOffPair fourDistinct
    have hu := h1 i j k l
    have hv := h2 i j k l
    have hw := h2 j i k l
    grind
  have ha : quadAverage a = (∑ i, ∑ j, ∑ l,
      if i ≠ j ∧ i ≠ l ∧ j ≠ l then f i j i l else 0) / (Fintype.card I : ℝ) ^ 4 := by
    simp only [quadAverage, a, ← ite_sum_zero, sum_ite_eq', mem_univ, ite_true]
  have hb := quadAverage_swap_left (fun i j k l ↦ a i j k l + a i j l k)
  unfold quadPart
  simp_rw [he]
  rw [quadAverage_add, hb, quadAverage_add, quadAverage_swap_right a, ha]
  ring

end ELU
