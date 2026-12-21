/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Moments.GaussianPairMoments
public import ELU.Probability.Gaussian.Moments.ProductThirdMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform third-moment bound for centered Gaussian products

The constants do not depend on the correlation or either marginal variance.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
  {a b c : ℝ}

/-- Cauchy–Schwarz and the Gaussian sixth moment. -/
theorem GaussianPair.product_third (h : GaussianPair μ X Y a b c) :
    (∫ ω, |X ω * Y ω| ^ 3 ∂μ) ≤ 15 * (√(a * b)) ^ 3 := by
  have := h.gaussian.isProbabilityMeasure
  have ha : 0 ≤ a := h.var_left ▸ variance_nonneg X μ
  have hb : 0 ≤ b := h.var_right ▸ variance_nonneg Y μ
  refine (product_third_le_sixth ((allMoments_gaussian h.gaussian.fst).pow 3 2 (by simp))
    ((allMoments_gaussian h.gaussian.snd).pow 3 2 (by simp))).trans ?_
  rw [gaussian_sixth h.gaussian.fst h.mean_left, gaussian_sixth h.gaussian.snd h.mean_right,
    h.var_left, h.var_right]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), mul_pow,
    ← pow_mul, Nat.mul_comm, pow_mul, sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

/-- A centered product has third absolute moment at most 64 times
the cube of its standard deviation. -/
theorem GaussianPair.product_centered_third (h : GaussianPair μ X Y a b c) :
    (∫ ω, |X ω * Y ω - c| ^ 3 ∂μ) ≤ 64 * (√(a * b + c ^ 2)) ^ 3 := by
  have := h.gaussian.isProbabilityMeasure
  have ha : 0 ≤ a := h.var_left ▸ variance_nonneg X μ
  have hb : 0 ≤ b := h.var_right ▸ variance_nonneg Y μ
  have hc : |c| ≤ √(a * b + c ^ 2) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))
  have hv : √(a * b) ≤ √(a * b + c ^ 2) :=
    sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  refine (integral_sub_cube_le (h.product_moments 3 (by simp)) c).trans ?_
  linarith only [h.product_third, pow_le_pow_left₀ (abs_nonneg _) hc 3,
    pow_le_pow_left₀ (sqrt_nonneg _) hv 3]

end ELU
