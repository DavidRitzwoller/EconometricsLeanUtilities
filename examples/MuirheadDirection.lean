import ELU.Literature.MuirheadDirection.Theorem
import Mathlib.Tactic.NormNum

open ELU Matrix MeasureTheory ProbabilityTheory Finset

example (Ω I : Type*) [MeasurableSpace Ω] [Fintype I] :
    GaussianDirectionMoments Ω I :=
  muirhead_direction_moments Ω I

-- Fourth moment of one coordinate of the uniform direction in three dimensions.
example :
    (∫ x, unitDirection x 0 ^ 4 ∂Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 1)) =
      (1 : ℝ) / 5 := by
  have ht : 0 < ∑ i, (1 : Matrix (Fin 3) (Fin 3) ℝ) i i := by simp
  have h := muirhead_direction_moments _ _ (gaussianVector_pi (Fin 3))
    (transpose_one) (one_mul _) ht (Pi.single 0 1) 2
  norm_num [prod_range_succ, single_dotProduct] at h
  exact h
