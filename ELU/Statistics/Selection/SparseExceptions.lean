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
# Entry bounds with a sparse set of exceptions
-/

@[expose] public section
open Finset
namespace ELU
variable {I : Type*} [Fintype I] [DecidableEq I] {s : ℕ} {p B : ℝ}

/-- A bound on the zero set of a sparse matrix with an arbitrary uniform
upper bound on the remaining entries. The function may have either sign. -/
theorem sparse_exception_sum (a f : I → I → ℝ)
    (hs : ∀ i, #{k | k ≠ i ∧ a i k ≠ 0} ≤ s)
    (hp : 0 ≤ p) (hb : 0 ≤ B) (hz : ∀ i j, a i j = 0 → f i j ≤ p)
    (hf : ∀ i j, f i j ≤ B) :
    (∑ i, ∑ j, f i j) ≤ (Fintype.card I : ℝ) ^ 2 * p +
      Fintype.card I * (((s : ℝ) + 1) * B) := by
  let g (i j : I) := max 0 (f i j - p)
  have hg : |∑ i, ∑ j, g i j| ≤ (Fintype.card I : ℝ) * (((s : ℝ) + 1) * B) := by
    apply abs_double_sum_le_of_sparse a g hs _ hb
    · intro i j
      rw [abs_of_nonneg (le_max_left _ _ : 0 ≤ g i j)]
      exact max_le hb ((sub_le_self _ hp).trans (hf i j))
    · exact fun i j h ↦ max_eq_left (sub_nonpos.mpr (hz i j h))
  have he (i j : I) : f i j ≤ p + g i j := by
    have ht : f i j - p ≤ g i j := le_max_right _ _
    linarith
  refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ he i j).trans ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sq, mul_assoc]
  exact add_le_add le_rfl ((le_abs_self _).trans hg)

end ELU
