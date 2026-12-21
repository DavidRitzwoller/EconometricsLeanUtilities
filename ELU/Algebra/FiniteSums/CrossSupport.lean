/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FiniteSums.RowAggregation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sparse support connecting two pairs of indices
-/

@[expose] public section
open Finset
namespace ELU

variable {I : Type*} [Fintype I] [DecidableEq I] {D : ℝ} {s : ℕ}

/-- Real indicator of membership in the support of a row. -/
noncomputable def entrySupport (x : ℝ) : ℝ := if x = 0 then 0 else 1

theorem entrySupport_nonneg (x : ℝ) : 0 ≤ entrySupport x := by
  unfold entrySupport
  split <;> norm_num

theorem sum_entrySupport (a : I → ℝ) (i : I) (hs : #{k | k ≠ i ∧ a k ≠ 0} ≤ s) :
    (∑ k, entrySupport (a k)) ≤ (s : ℝ) + 1 := by
  have he := sparse_row_sum_le i a (fun k ↦ entrySupport (a k)) hs
    (fun k hk ↦ by simp [entrySupport, hk]) zero_le_one
    (fun k ↦ by unfold entrySupport; split <;> norm_num)
  simpa only [abs_of_nonneg (entrySupport_nonneg _), mul_one] using he

/-- The union bound for two fixed rows and the two ends of an edge. -/
theorem dependent_pair_sum (a w : I → I → ℝ) (i j : I) (f : I → I → ℝ)
    (hs : ∀ u, #{k | k ≠ u ∧ a u k ≠ 0} ≤ s)
    (hw : ∀ k, (∑ l, |w k l|) ≤ D) (hsym : ∀ k l, w k l = w l k)
    (hf : ∀ k l, |f k l| ≤ 1)
    (hz : ∀ k l, a i k = 0 → a i l = 0 → a j k = 0 → a j l = 0 → f k l = 0) :
    |∑ k, ∑ l, w k l * f k l| ≤ 4 * ((s : ℝ) + 1) * D := by
  let g (k : I) := entrySupport (a i k) + entrySupport (a j k)
  have hg (k : I) : 0 ≤ g k := add_nonneg (entrySupport_nonneg _) (entrySupport_nonneg _)
  have hD : 0 ≤ D := le_trans (sum_nonneg fun _ _ ↦ abs_nonneg _) (hw i)
  have h1 : (∑ k, ∑ l, g k * |w k l|) ≤ 2 * ((s : ℝ) + 1) * D := by
    simp_rw [← Finset.mul_sum]
    refine (sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hw k) (hg k)).trans ?_
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ hD
    unfold g
    rw [sum_add_distrib, two_mul]
    exact add_le_add (sum_entrySupport _ i (hs i)) (sum_entrySupport _ j (hs j))
  have h2 : (∑ k, ∑ l, g l * |w k l|) ≤ 2 * ((s : ℝ) + 1) * D := by
    rw [sum_comm]
    convert h1 using 1
    exact sum_congr rfl fun l _ ↦ sum_congr rfl fun k _ ↦ by rw [hsym k l]
  have ht (k l : I) : |f k l| ≤ g k + g l := by
    by_cases h : a i k = 0 ∧ a i l = 0 ∧ a j k = 0 ∧ a j l = 0
    · rw [hz k l h.1 h.2.1 h.2.2.1 h.2.2.2, abs_zero]
      exact add_nonneg (hg k) (hg l)
    refine (hf k l).trans ?_
    unfold g entrySupport
    split_ifs <;> norm_num
    tauto
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ k, ∑ l,
    (g k * |w k l| + g l * |w k l|)) (sum_le_sum fun k _ ↦
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ ↦ ?_)) ?_)
  · exact (abs_mul _ _).le.trans ((mul_le_mul_of_nonneg_left (ht k l) (abs_nonneg _)).trans_eq
      (show |w k l| * (g k + g l) = g k * |w k l| + g l * |w k l| by ring))
  · simp only [sum_add_distrib]
    linarith only [h1, h2]

/-- Sum coefficients over pairs connected by any of four cross entries. -/
theorem dependent_quad_sum (a w : I → I → ℝ) (f : I → I → I → I → ℝ)
    (hs : ∀ i, #{k | k ≠ i ∧ a i k ≠ 0} ≤ s)
    (hw : ∀ i, (∑ j, |w i j|) ≤ D) (hsym : ∀ i j, w i j = w j i)
    (hf : ∀ i j k l, |f i j k l| ≤ 1)
    (hz : ∀ i j k l, a i k = 0 → a i l = 0 → a j k = 0 → a j l = 0 → f i j k l = 0) :
    |∑ i, ∑ j, ∑ k, ∑ l, w i j * w k l * f i j k l| ≤
      4 * Fintype.card I * ((s : ℝ) + 1) * D ^ 2 := by
  have hD : 0 ≤ (4 * ((s : ℝ) + 1) * D) ∨ IsEmpty I := by
    cases isEmpty_or_nonempty I with
    | inl he => exact Or.inr he
    | inr he =>
      have hd : 0 ≤ D := le_trans (sum_nonneg fun _ _ ↦ abs_nonneg _) (hw he.some)
      exact Or.inl (by positivity)
  rcases hD with hd | hd
  · have ht := abs_double_sum_mul_le_of_rows w
      (fun i j ↦ ∑ k, ∑ l, w k l * f i j k l) hw hd
      (fun i j ↦ dependent_pair_sum a w i j _ hs hw hsym (hf i j) (hz i j))
    simp only [Finset.mul_sum, ← mul_assoc] at ht
    exact ht.trans_eq (by ring)
  · simp

end ELU
