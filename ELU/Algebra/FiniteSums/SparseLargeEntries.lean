/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FiniteSums.RowAggregation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Row sums with sparse support and a separate bound for large entries
-/

@[expose] public section
open Finset
namespace ELU

variable {I : Type*} [Fintype I] {B C D ρ : ℝ} {s : ℕ}

/-- The number above a positive cutoff is controlled by the absolute sum. -/
theorem large_entry_count (a : I → ℝ) (hr : 0 < ρ) (ha : (∑ k, |a k|) ≤ D) :
    (#{k | ρ < |a k|} : ℝ) ≤ D / ρ := by
  rw [le_div_iff₀ hr, ← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun k hk ↦ (mem_filter.mp hk).2.le).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ abs_nonneg _).trans ha

variable [DecidableEq I]

theorem sparse_large_row (i : I) (a f : I → ℝ) (hr : 0 < ρ) (ha : (∑ k, |a k|) ≤ D)
    (hs : #{k | k ≠ i ∧ a k ≠ 0} ≤ s) (hz : ∀ k, a k = 0 → f k = 0)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hw : ∀ k, |a k| ≤ ρ → |f k| ≤ B)
    (hl : ∀ k, ρ < |a k| → |f k| ≤ C) :
    (∑ k, |f k|) ≤ ((s : ℝ) + 1) * B + D / ρ * C := by
  let g (k : I) := if |a k| ≤ ρ then f k else 0
  have he (k : I) : |f k| = |g k| + if ρ < |a k| then |f k| else 0 := by
    by_cases h : |a k| ≤ ρ
    · simp [g, h, not_lt.mpr h]
    · simp [g, h, not_le.mp h]
  rw [sum_congr rfl (fun k _ ↦ he k), sum_add_distrib, ← sum_filter]
  refine add_le_add (sparse_row_sum_le i a g hs ?_ hb ?_) ?_
  · intro k hk
    simp [g, hz k hk]
  · intro k
    by_cases h : |a k| ≤ ρ
    · simpa [g, h] using hw k h
    · simpa [g, h] using hb
  · refine (sum_le_sum (g := fun _ ↦ C) fun k hk ↦ hl k (mem_filter.mp hk).2).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (large_entry_count a hr ha) hc

/-- Apply the two row bounds before summing a signed array. -/
theorem sparse_large_sum (a f : I → I → ℝ) (hr : 0 < ρ) (ha : ∀ i, (∑ k, |a i k|) ≤ D)
    (hs : ∀ i, #{k | k ≠ i ∧ a i k ≠ 0} ≤ s) (hz : ∀ i k, a i k = 0 → f i k = 0)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hw : ∀ i k, |a i k| ≤ ρ → |f i k| ≤ B)
    (hl : ∀ i k, ρ < |a i k| → |f i k| ≤ C) :
    |∑ i, ∑ k, f i k| ≤ (Fintype.card I : ℝ) * (((s : ℝ) + 1) * B + D / ρ * C) :=
  abs_double_sum_le_of_rows f fun i ↦
    sparse_large_row i (a i) (f i) hr (ha i) (hs i) (hz i) hb hc (hw i) (hl i)

end ELU
