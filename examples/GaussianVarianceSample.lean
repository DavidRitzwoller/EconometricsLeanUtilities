import ELU.Probability.Gaussian.Likelihood.GaussianVarianceMGF
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open ELU MeasureTheory Real

-- Increase the left variance from one to two and halve the right
-- variance. The two log determinant contributions cancel.
example (d : ℕ) :
    (∫ z, exp (leftSquares z / 4 - rightSquares z / 2) ∂varianceSample d 1 1) = 1 := by
  have he := integral_varianceSample_change one_pos one_pos (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (fun _ : PairSample d ↦ (1 : ℝ))
  rw [integral_const, probReal_univ, one_smul] at he
  have hh (z : PairSample d) :
      varianceLogRatio d 1 2 (leftSquares z) + varianceLogRatio d 1 (1 / 2) (rightSquares z) =
      leftSquares z / 4 - rightSquares z / 2 := by
    simp only [varianceLogRatio, Real.log_one, Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  simp_rw [hh, mul_one] at he
  exact he.symm
