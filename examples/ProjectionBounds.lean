import ELU.Algebra.Projections.ProjectionBounds
import Mathlib.Tactic.NormNum

open ELU Matrix Real
open scoped Matrix

namespace ThreeObservations

noncomputable def H := centeringMatrix 3

noncomputable def x : Fin 3 → ℝ := ![1, 0, -1]

noncomputable def P := Matrix.of (residualWeight x)

theorem symmetric : H.IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact centering_transpose _

theorem centered (i : Fin 3) : ∑ j, H i j = 0 := by
  have ht := centered_row_sum (1 : Matrix (Fin 3) (Fin 3) ℝ) i
  rw [Matrix.mul_one, centering_transpose, centering_mul_self] at ht
  exact ht

-- Projection increases covariance by one half between
-- the first and last observations relative to the centered matrix.
example : (P * H * Pᵀ) 0 2 - H 0 2 = 1 / 2 := by
  unfold P
  rw [residual_congruence_sub symmetric centered]
  rw [show H *ᵥ x = x by
    rw [H, centering_mulVec]
    ext i
    norm_num [center, sampleMean, x, Fin.sum_univ_succ]]
  norm_num [x, dotProduct, Fin.sum_univ_succ]

-- Allow a tenth of error in each diagonal and in the off-diagonal.
example : |√((11 / 10) * (9 / 10)) - 1| +
    |(1 / 10) / √((11 / 10) * (9 / 10))| ≤ 3 * (1 / 10) :=
  pair_parameters_close (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end ThreeObservations
