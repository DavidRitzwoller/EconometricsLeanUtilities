/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Conditional.PairAverage
public import ELU.Algebra.FiniteSums.RowAggregation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Moment bounds for sparse averages over ordered pairs
-/

@[expose] public section
open MeasureTheory Finset
open scoped ENNReal
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I] {μ : Measure Ω}
  {p : ℝ≥0∞} {X : I → I → Ω → ℝ} {B C : ℝ} {s : ℕ}

theorem lpNorm_pairAverage_rows (h : ∀ i j, MemLp (X i j) p μ) (hp : 1 ≤ p)
    (he : ∀ i, (∑ j, lpNorm (X i j) p μ) ≤ B) :
    lpNorm (pairAverage X) p μ ≤ B / Fintype.card I := by
  refine (lpNorm_pairAverage_le h hp).trans ?_
  have ht := sum_le_sum (s := univ) fun i _ ↦ he i
  rw [sum_const, card_univ, nsmul_eq_mul] at ht
  refine (div_le_div_of_nonneg_right ht (sq_nonneg _)).trans_eq ?_
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  field_simp

variable [DecidableEq I]

theorem lpNorm_pairAverage_sparse (a : I → I → ℝ) (h : ∀ i j, MemLp (X i j) p μ)
    (hp : 1 ≤ p) (hs : ∀ i, #{j | j ≠ i ∧ a i j ≠ 0} ≤ s)
    (hz : ∀ i j, a i j = 0 → X i j = 0) (hb : 0 ≤ B)
    (he : ∀ i j, lpNorm (X i j) p μ ≤ B) :
    lpNorm (pairAverage X) p μ ≤ ((s : ℝ) + 1) * B / Fintype.card I := by
  apply lpNorm_pairAverage_rows h hp
  intro i
  have ht := sparse_row_sum_le i (a i) (fun j ↦ lpNorm (X i j) p μ) (hs i)
    (fun j hj ↦ by rw [hz i j hj, lpNorm_zero]) hb
    (fun j ↦ by rw [abs_of_nonneg lpNorm_nonneg]; exact he i j)
  simpa only [abs_of_nonneg lpNorm_nonneg] using ht

/-- The diagonal and off-diagonal bounds can have different orders. -/
theorem lpNorm_pairAverage_diagonal (a : I → I → ℝ) (h : ∀ i j, MemLp (X i j) p μ)
    (hp : 1 ≤ p) (hs : ∀ i, #{j | j ≠ i ∧ a i j ≠ 0} ≤ s)
    (hz : ∀ i j, a i j = 0 → X i j = 0) (hb : 0 ≤ B)
    (he : ∀ i j, i ≠ j → lpNorm (X i j) p μ ≤ B) (hd : ∀ i, lpNorm (X i i) p μ ≤ C) :
    lpNorm (pairAverage X) p μ ≤ (C + s * B) / Fintype.card I := by
  apply lpNorm_pairAverage_rows h hp
  intro i
  rw [← add_sum_erase _ _ (mem_univ i)]
  refine add_le_add (hd i) ?_
  let S := univ.filter fun j ↦ j ≠ i ∧ a i j ≠ 0
  have heq : (∑ j ∈ S, lpNorm (X i j) p μ) = ∑ j ∈ univ.erase i, lpNorm (X i j) p μ := by
    refine sum_subset (fun j hj ↦ mem_erase.mpr ⟨(mem_filter.mp hj).2.1, mem_univ _⟩) ?_
    intro j hj h
    have ha : a i j = 0 := by
      by_contra hh
      exact h (mem_filter.mpr ⟨mem_univ _, (mem_erase.mp hj).1, hh⟩)
    rw [hz i j ha, lpNorm_zero]
  rw [← heq]
  refine (sum_le_sum (g := fun _ ↦ B) fun j hj ↦
    he i j (mem_filter.mp hj).2.1.symm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs i)) hb

end ELU
