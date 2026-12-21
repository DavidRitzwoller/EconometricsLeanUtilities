/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Bounds for sums over rows

Allow each row to have a distinguished diagonal entry in addition to a
prescribed number of off-diagonal entries. A second bound uses row sums
of absolute values and requires no sparsity.
-/

@[expose] public section
open Finset
namespace ELU

variable {I J : Type*} [Fintype I] [Fintype J] {B C : ℝ}

/-- A single bound on absolute row sums controls the entire signed sum. -/
theorem abs_double_sum_le_of_rows (f : I → J → ℝ) (h : ∀ i, (∑ j, |f i j|) ≤ B) :
    |∑ i, ∑ j, f i j| ≤ (Fintype.card I : ℝ) * B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := univ) fun i _ ↦ (abs_sum_le_sum_abs (f i) univ).trans (h i)

/-- Apply a uniform entry error to a matrix of weights with bounded
absolute row sums. -/
theorem abs_double_sum_mul_le_of_rows (w f : I → J → ℝ)
    (hw : ∀ i, (∑ j, |w i j|) ≤ B) (hc : 0 ≤ C) (hf : ∀ i j, |f i j| ≤ C) :
    |∑ i, ∑ j, w i j * f i j| ≤ (Fintype.card I : ℝ) * (B * C) := by
  apply abs_double_sum_le_of_rows
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hw i) hc)
  rw [Finset.sum_mul]
  exact sum_le_sum fun j _ ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf i j) (abs_nonneg _)

variable [DecidableEq I] {s : ℕ}

/-- Bound a sum by restricting it to the union of a designated index
and the remaining nonzero entries of a reference row. -/
theorem sparse_row_sum_le (i : I) (a f : I → ℝ)
    (hs : #{k | k ≠ i ∧ a k ≠ 0} ≤ s)
    (hz : ∀ k, a k = 0 → f k = 0) (hb : 0 ≤ B) (hf : ∀ k, |f k| ≤ B) :
    (∑ k, |f k|) ≤ ((s : ℝ) + 1) * B := by
  let S : Finset I := insert i (univ.filter (fun k ↦ k ≠ i ∧ a k ≠ 0))
  have hc : #S ≤ s + 1 := (card_insert_le _ _).trans (Nat.succ_le_succ hs)
  have he : (∑ k ∈ S, |f k|) = ∑ k, |f k| := by
    apply sum_subset (subset_univ _)
    intro k _ hk
    apply abs_eq_zero.mpr
    apply hz
    by_contra h
    exact hk (mem_insert.mpr (or_iff_not_imp_left.mpr fun hki ↦
      mem_filter.mpr ⟨mem_univ k, hki, h⟩))
  rw [← he]
  have hn : (#S : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn hb)
  simpa only [sum_const, nsmul_eq_mul] using
    sum_le_sum (s := S) fun k _ ↦ hf k

/-- Uniformly bounded entries supported on a sparse square matrix.
The diagonal contributes at most one additional term per row. -/
theorem abs_double_sum_le_of_sparse (a f : I → I → ℝ)
    (hs : ∀ i, #{k | k ≠ i ∧ a i k ≠ 0} ≤ s)
    (hz : ∀ i k, a i k = 0 → f i k = 0) (hb : 0 ≤ B) (hf : ∀ i k, |f i k| ≤ B) :
    |∑ i, ∑ k, f i k| ≤ (Fintype.card I : ℝ) * (((s : ℝ) + 1) * B) :=
  abs_double_sum_le_of_rows f fun i ↦ sparse_row_sum_le i (a i) (f i) (hs i) (hz i) hb (hf i)

end ELU
