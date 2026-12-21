import ELU.Statistics.Decision.RootMeanSquare
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory

-- This includes a point mass when the variance parameter is zero.
example (m a b : ℝ) (v : NNReal) :
    |Real.sqrt (∫ x, (x - a) ^ 2 ∂gaussianReal m v) - (|b|)| ≤
      Real.sqrt (v : ℝ) + |m - a - b| := by
  have h : MemLp (id : ℝ → ℝ) 2 (gaussianReal m v) :=
    memLp_id_gaussianReal' 2 (by simp)
  have e := ELU.abs_rmse_sub_abs_le h a b
  rw [variance_id_gaussianReal, integral_sub (h.integrable one_le_two)
    (integrable_const a), integral_const] at e
  simpa [id, integral_id_gaussianReal] using e
