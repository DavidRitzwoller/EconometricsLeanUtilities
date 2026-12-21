import ELU.Probability.Gaussian.Moments.GaussianProductExpansion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open ELU MeasureTheory ProbabilityTheory Real

-- With no correlation the product transform reduces to the inverse
-- square root of one minus the squared argument.
example (t : ℝ) (ht : |t| < 1) :
    mgf (fun z ↦ z.1 * z.2) standardPair t = (√(1 - t ^ 2))⁻¹ := by
  have he : t ^ 2 < 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have hg : gaussianProduct 0 = fun z ↦ z.1 * z.2 := by funext z; simp [gaussianProduct]
  simpa [hg] using mgf_gaussianProduct (ρ := 0) (t := t) (by norm_num)
    (by simpa using sub_pos.mpr he)

-- At perfect correlation the transform is that of a squared Gaussian.
example (t : ℝ) (ht : t < 1 / 2) :
    mgf (fun z ↦ z.1 ^ 2) standardPair t = (√(1 - 2 * t))⁻¹ := by
  have hg : gaussianProduct 1 = fun z ↦ z.1 ^ 2 := by funext z; simp [gaussianProduct, sq]
  simpa [hg] using mgf_gaussianProduct (ρ := 1) (t := t) (by norm_num)
    (by norm_num; linarith)

example : |cgf (standardizedProduct (-1)) standardPair (1 / 4) - (1 / 4) ^ 2 / 2| ≤
    56 * |(1 / 4 : ℝ)| ^ 3 :=
  (standardizedProduct_expansion (by norm_num : |(-1 : ℝ)| ≤ 1)
    (by norm_num : |(1 / 4 : ℝ)| ≤ 1 / 4)).2
