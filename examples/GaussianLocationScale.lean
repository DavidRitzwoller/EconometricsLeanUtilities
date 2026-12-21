import ELU.Probability.Gaussian.Arrays.GaussianLocationScale
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory ELU Real Set

-- A point mass right at the threshold tests the left limit.
example (a : ℝ) (ha : 0 < a) :
    (Measure.dirac a).real {z | a ≤ |z|} = 1 ∧
      (Measure.dirac a).real (Iio a) = 0 := by
  rw [abs_tail_eq_cdf _ ha, cdf_eq_real]
  have h : a ∉ Iic (-a) := by rw [mem_Iic]; linarith
  simp [measureReal_def, h]

-- Varying means and variances. The location term uses the first scale.
example (x u v : ℝ) :
    |cdf (gaussianReal 0 1) ((x - u) / 3) - cdf (gaussianReal 0 1) ((x - v) / 2)| ≤
      |u - v| / 3 + |log (3 / 2)| :=
  gaussian_cdf_location_scale x u v (by norm_num) (by norm_num)
