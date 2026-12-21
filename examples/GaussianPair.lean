import ELU.Probability.Gaussian.Arrays.GaussianPairProduct
import Mathlib.Tactic.NormNum

open ELU MeasureTheory ProbabilityTheory Real

-- A singular covariance matrix with unequal standard deviations.
example : IdentDistrib (standardizedProduct (-1))
    (fun z : ℝ × ℝ ↦ (2 * z.1 * (3 * (-z.1)) / (2 * 3) - (-1)) / √(1 + (-1 : ℝ) ^ 2))
    standardPair standardPair := by
  have h := standardPair_gaussianPair.correlate (by norm_num : (0 : ℝ) ≤ 2 ^ 2)
    (by norm_num : (0 : ℝ) ≤ 3 ^ 2) (by norm_num : |(-1 : ℝ)| ≤ 1)
  have he := h.product_identDistrib (by norm_num) (by norm_num) (ρ := -1) (by
    rw [mul_comm _ (-1), mul_div_cancel_right₀ _ (by positivity)])
  simpa only [sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), sqrt_sq (by norm_num : (0 : ℝ) ≤ 3),
    neg_one_sq, sub_self, Real.sqrt_zero, zero_mul, add_zero, neg_one_mul] using he

-- A vanishing first variance makes the product zero regardless of the
-- representation coefficient chosen for the other coordinate.
example (ρ : ℝ) (hρ : |ρ| ≤ 1) :
    ∀ᵐ z ∂standardPair, (√0 * z.1) * (√1 * (ρ * z.1 + √(1 - ρ ^ 2) * z.2)) = 0 :=
  (standardPair_gaussianPair.correlate le_rfl zero_le_one hρ).product_zero (by simp)
