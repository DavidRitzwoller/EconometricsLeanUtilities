import ELU.Probability.Gaussian.Moments.GaussianProductThird
import ELU.Probability.Gaussian.Arrays.GaussianPairProduct
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory ELU Real

-- Unequal variances with an arbitrary correlation, including the endpoints.
example {r : ℝ} (hr : |r| ≤ 1) :
    let Y := fun z : ℝ × ℝ ↦ 2 * (r * z.1 + √(1 - r ^ 2) * z.2)
    (∫ z, (z.1 * Y z - 2 * r) ^ 2 ∂standardPair) = 4 + (2 * r) ^ 2 ∧
    (∫ z, |z.1 * Y z - 2 * r| ^ 3 ∂standardPair) ≤ 64 * (√(4 + (2 * r) ^ 2)) ^ 3 := by
  have h := standardPair_gaussianPair.correlate (a := 1) (b := 4) (by norm_num) (by norm_num) hr
  have hs : √4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  simpa only [hs, sqrt_one, one_mul] using
    And.intro h.product_centered_second h.product_centered_third

example : (∫ x, x ^ 6 ∂gaussianReal 0 1) = 15 := by
  have h : HasGaussianLaw (fun x ↦ x) (gaussianReal 0 1) := IsGaussian.hasGaussianLaw_id
  simpa [variance_id_gaussianReal] using gaussian_sixth h integral_id_gaussianReal
