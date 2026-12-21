import ELU.Analysis.Fourier.FejerLaw
import Mathlib.Tactic.Ring

open ELU MeasureTheory ProbabilityTheory Real

-- The mass gained to the right of zero equals the mass lost to
-- the left, by oddness of the sine primitive.
example (x : ℝ) :
    cdf fejerLaw x + cdf fejerLaw (-x) = 2 * cdf fejerLaw 0 := by
  have h : fejerPrimitive (-x) = -fejerPrimitive x := by
    simp only [fejerPrimitive, fejerWave, mul_neg, sin_neg, neg_div, integral_neg]
  rw [fejerLaw_cdf_add x, fejerLaw_cdf_add (-x), h]
  ring
