import ELU.Algebra.Matrices.ResidualScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open ELU Matrix Real

namespace TwoCoordinates

noncomputable def B : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 1 / 2

theorem symmetric : B.IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp [B, eq_comm]

theorem spectrum (j : Fin 2) :
    1 / 2 ≤ symmetric.eigenvalues j ∧ symmetric.eigenvalues j ≤ 3 / 2 := by
  refine eigenvalue_bounds symmetric ?_ ?_ j
  · intro x
    simp [B, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0 + x 1)]
  · intro x
    simp [B, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0 - x 1)]

example (j : Fin 2) :
    |symmetric.eigenvalues j / √(∑ i, symmetric.eigenvalues i ^ 2)| ≤ 3 / √2 := by
  simpa using normalized_weight_bound (by norm_num) spectrum j

example : (∑ j, symmetric.eigenvalues j ^ 2) = 5 / 2 := by
  rw [sum_eigenvalues_sq]
  norm_num [B, Fin.sum_univ_two]

-- Regressing the second variable on the first removes one quarter of
-- its variance, and changes the squared Frobenius norm from 1 to 9/16.
example : (∑ j : Fin 1, residualCov B 0 Fin.succ j j) = 3 / 4 := by
  rw [residualCov_trace (n := 1) (by simp [B])]
  norm_num [B, Fin.sum_univ_one]

example : (∑ i : Fin 1, ∑ j : Fin 1, residualCov B 0 Fin.succ i j ^ 2) = 9 / 16 := by
  norm_num [residualCov, B, Fin.sum_univ_one]

end TwoCoordinates
