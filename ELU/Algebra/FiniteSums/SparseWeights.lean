/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FiniteSums.CrossSupport
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for sums over a sparse support
-/

@[expose] public section
open Finset
namespace ELU

variable {I : Type*} [Fintype I] [DecidableEq I] {s : ℕ} {C p : ℝ}

/-- Count the at most s nonzero off-diagonal entries at cost C and
pay the smaller envelope p throughout the remaining row. -/
theorem sparse_two_level_row (i : I) (a f : I → ℝ)
    (hs : #{j | j ≠ i ∧ a j ≠ 0} ≤ s) (hc : 0 ≤ C) (hp : 0 ≤ p)
    (hf : ∀ j, i ≠ j → |f j| ≤ C) (hz : ∀ j, i ≠ j → a j = 0 → |f j| ≤ p) :
    |∑ j, if i ≠ j then f j else 0| ≤ s * C + Fintype.card I * p := by
  have hb (j : I) : |if i ≠ j then f j else 0| ≤
      (if j ≠ i ∧ a j ≠ 0 then C else 0) + p := by
    by_cases h : i = j
    · simp [h, hp]
    by_cases hj : a j = 0
    · simpa [h,hj] using hz j h hj
    · simpa [h,Ne.symm h,hj] using (hf j h).trans (le_add_of_nonneg_right hp)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ ↦ hb j).trans ?_)
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hc) le_rfl

variable {D e : ℝ}

/-- Sum the entries touching the sparse support of an edge. -/
theorem sparse_edge_weight (a : I → I → ℝ) (w : I → ℝ)
    (hs : ∀ k, #{l | l ≠ k ∧ a k l ≠ 0} ≤ s) (ha : ∀ k l, a k l = a l k)
    (hw : (∑ k, w k ^ 2) ≤ D) (he : 0 ≤ e) :
    (∑ k, ∑ l, (w k ^ 2 + w l ^ 2 + e) * entrySupport (a k l)) ≤
      (2 * D + Fintype.card I * e) * (s + 1 : ℝ) := by
  have h1 : (∑ k, ∑ l, w k ^ 2 * entrySupport (a k l)) ≤ D * (s + 1 : ℝ) := by
    simp only [← Finset.mul_sum]
    refine (sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (sum_entrySupport _ k (hs k))
      (sq_nonneg (w k))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hw (by positivity)
  have h2 : (∑ k, ∑ l, w l ^ 2 * entrySupport (a k l)) ≤ D * (s + 1 : ℝ) := by
    rw [sum_comm]
    convert h1 using 1
    exact sum_congr rfl fun l _ ↦ sum_congr rfl fun k _ ↦ by rw [ha k l]
  have h3 : (∑ k, ∑ l, e * entrySupport (a k l)) ≤
      Fintype.card I * e * (s + 1 : ℝ) := by
    simp only [← Finset.mul_sum]
    have ht := sum_le_sum (s := univ) fun k _ ↦ sum_entrySupport _ k (hs k)
    rw [sum_const, card_univ, nsmul_eq_mul] at ht
    exact (mul_le_mul_of_nonneg_left ht he).trans_eq (by ring)
  simp only [add_mul, sum_add_distrib]
  linarith only [h1,h2,h3]

end ELU
