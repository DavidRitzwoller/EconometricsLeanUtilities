/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential tests with integrable log likelihood ratios
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  {L X : Ω → ℝ} {a : ℝ}

/-- Cancel a strictly positive likelihood inside the exponential. -/
theorem exp_likelihood_cancel (hL : Measurable L)
    (he : ν = μ.withDensity (fun ω ↦ ENNReal.ofReal (exp (L ω))))
    (hi : Integrable (fun ω ↦ exp (X ω)) μ) :
    Integrable (fun ω ↦ exp (X ω - L ω)) ν ∧
      (∫ ω, exp (X ω - L ω) ∂ν) = ∫ ω, exp (X ω) ∂μ := by
  have hm : Measurable (fun ω ↦ ENNReal.ofReal (exp (L ω))) := by fun_prop
  rw [he, integrable_withDensity_iff_integrable_smul' hm (by simp),
    integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  simpa only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul, ← exp_add, add_sub_cancel]
    using And.intro hi (rfl : (∫ ω, exp (X ω) ∂μ) = ∫ ω, exp (X ω) ∂μ)

variable [IsProbabilityMeasure ν]

/-- A single exponential-moment bound transfers a test mean to a second
probability measure at the cost of the mean log likelihood ratio. -/
theorem entropy_test_bound (hL : Measurable L) (hl : Integrable L ν)
    (he : ν = μ.withDensity (fun ω ↦ ENNReal.ofReal (exp (L ω))))
    (hx : Integrable X ν) (hi : Integrable (fun ω ↦ exp (X ω)) μ)
    (hb : (∫ ω, exp (X ω) ∂μ) ≤ exp a) :
    ν[X] ≤ ν[L] + a := by
  obtain ⟨hj,hu⟩ := exp_likelihood_cancel hL he hi
  have hg : (∫ ω, X ω - L ω - a + 1 ∂ν) ≤ ∫ ω, exp (X ω - L ω) * exp (-a) ∂ν := by
    refine integral_mono ((((hx.sub hl).sub (integrable_const a))).add (integrable_const _))
      (hj.mul_const _) fun ω ↦ ?_
    rw [← exp_add, ← sub_eq_add_neg]
    exact add_one_le_exp _
  have h1 : Integrable (fun ω ↦ X ω - L ω) ν := hx.sub hl
  have h2 : Integrable (fun ω ↦ X ω - L ω - a) ν := h1.sub (integrable_const a)
  rw [integral_add h2 (integrable_const _),
    integral_sub h1 (integrable_const _), integral_sub hx hl, integral_const,
    integral_const, probReal_univ, one_smul, one_smul, integral_mul_const, hu] at hg
  have ht := mul_le_mul_of_nonneg_right hb (exp_pos (-a)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at ht
  linarith

/-- The test parameter is free and may have either sign. -/
theorem subgaussian_entropy_test (hL : Measurable L) (hl : Integrable L ν)
    (he : ν = μ.withDensity (fun ω ↦ ENNReal.ofReal (exp (L ω))))
    (hx : Integrable X ν) {c : ℝ≥0} (hs : HasSubgaussianMGF X c μ) (t : ℝ) :
    t * ν[X] ≤ ν[L] + c * t ^ 2 / 2 := by
  rw [← integral_const_mul]
  exact entropy_test_bound hL hl he (hx.const_mul t) (hs.integrable_exp_mul t) (hs.mgf_le t)

end ELU
