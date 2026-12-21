import ELU.Probability.Gaussian.Moments.NormalizedGaussian
import Mathlib.Tactic.NormNum

open ELU Matrix MeasureTheory ProbabilityTheory

-- The normalized sum of two coordinates in dimension eight.
example :
    (∫ z, (unitDirection z 0 + unitDirection z 1) ^ 2
      ∂Measure.pi (fun _ : Fin 8 ↦ gaussianReal 0 1)) ≤ (1 : ℝ) / 2 := by
  let P : Matrix (Fin 8) (Fin 8) ℝ := 1
  have ht : 0 < ∑ i, P i i := by simp [P]
  have h := (gaussianVector_pi (Fin 8)).normalized_linear_moment Matrix.PosSemidef.one
    (P := P) transpose_one (one_mul _) ht (one_mul _) one_pos (by simp [P])
    (Pi.single 0 1 + Pi.single 1 1) 1
  norm_num [P, add_dotProduct, single_dotProduct, Pi.single_apply] at h
  exact h
