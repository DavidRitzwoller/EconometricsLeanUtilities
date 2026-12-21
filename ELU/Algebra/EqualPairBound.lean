/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module


public import ELU.Algebra.SharedPairSum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Two-level estimates for a sparse row and equal off-diagonal pairs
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

/-- Both possible orders of the second pair are included. -/
theorem quadPart_sameOffPair_bound (a : I → I → ℝ) (f : I → I → I → I → ℝ)
    (hs : ∀ i, #{j | j ≠ i ∧ a i j ≠ 0} ≤ s) (hc : 0 ≤ C) (hp : 0 ≤ p)
    (h2 : ∀ i j k l, f i j k l = f i j l k)
    (hf : ∀ i j, i ≠ j → |f i j i j| ≤ C)
    (hz : ∀ i j, i ≠ j → a i j = 0 → |f i j i j| ≤ p) :
    |quadPart sameOffPair f| ≤
      2 * (Fintype.card I * (s * C + Fintype.card I * p)) / (Fintype.card I : ℝ) ^ 4 := by
  have hr (i : I) :=
    sparse_two_level_row i (a i) (fun j ↦ f i j i j) (hs i) hc hp (hf i) (hz i)
  have he := sum_le_sum (s := univ) fun i _ ↦ hr i
  rw [sum_const, card_univ, nsmul_eq_mul] at he
  rw [quadPart_sameOffPair f h2, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (by positivity : 0 ≤ (Fintype.card I : ℝ) ^ 4)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans he) (by norm_num)) (by positivity)

end ELU
