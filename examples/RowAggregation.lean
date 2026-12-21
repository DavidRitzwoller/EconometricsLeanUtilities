import ELU.Algebra.FiniteSums.RowAggregation
import Mathlib.Tactic.NormNum

open ELU Finset

-- Three arbitrary diagonal errors bounded by two. No off-diagonal
-- entry is present, so the total signed error is at most six.
example (e : Fin 3 → ℝ) (he : ∀ i, |e i| ≤ 2) :
    |∑ i, ∑ k, (if k = i then e i else 0)| ≤ 6 := by
  let a := fun i k : Fin 3 ↦ if k = i then (1 : ℝ) else 0
  let f := fun i k : Fin 3 ↦ if k = i then e i else 0
  have hs (i : Fin 3) : #{k | k ≠ i ∧ a i k ≠ 0} ≤ 0 := by simp [a]
  have hz (i k : Fin 3) : a i k = 0 → f i k = 0 := by
    by_cases h : k = i <;> simp [a, f, h]
  have hf (i k : Fin 3) : |f i k| ≤ 2 := by
    by_cases h : k = i <;> simp [f, h, he i]
  have hb := abs_double_sum_le_of_sparse a f hs hz (by norm_num) hf
  norm_num [f] at hb ⊢
  exact hb
