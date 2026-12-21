import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import ELU.Algebra.FiniteSums.SharedPairSum

open ELU Finset

-- A constant kernel has twice as many equal or reversed pairs as
-- choices of its first off-diagonal pair.
example {I : Type*} [Fintype I] [DecidableEq I] :
    quadPart sameOffPair (fun _ _ _ _ : I ↦ 1) =
      2 * ((Fintype.card I : ℝ) * (Fintype.card I - 1)) / (Fintype.card I : ℝ) ^ 4 := by
  rw [quadPart_sameOffPair _ (by intros; rfl)]
  have he (i j : I) : (if i ≠ j then (1 : ℝ) else 0) = 1 - (if i = j then 1 else 0) := by
    by_cases h : i = j <;> simp [h]
  simp [he, sum_sub_distrib, mul_sub]

-- With two possible labels no pair of off-diagonal pairs uses three rows.
example : quadPart threeRows (fun _ _ _ _ : Fin 2 ↦ 1) = 0 := by
  rw [quadPart_threeRows _ (by intros; rfl) (by intros; rfl)]
  simp only [Fin.sum_univ_two]
  norm_num
