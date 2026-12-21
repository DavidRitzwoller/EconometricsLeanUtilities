/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianPair
public import ELU.Probability.Gaussian.Moments.GaussianProductMGF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Product representation for a centered Gaussian pair

Represent a pair with positive marginal variances using two independent
standard Gaussian variables. The second coefficient may vanish. A zero
marginal variance forces the product itself to vanish almost surely.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
    {a b c ρ : ℝ}

/-- The factors of the standard Gaussian product measure. -/
theorem standardPair_gaussianPair :
    GaussianPair standardPair Prod.fst Prod.snd 1 1 0 := by
  have hg : HasGaussianLaw (fun z : ℝ × ℝ ↦ (z.1, z.2)) standardPair :=
    IsGaussian.hasGaussianLaw_id
  have h₁ : IdentDistrib Prod.fst id standardPair (gaussianReal 0 1) :=
    measurePreserving_fst.hasLaw.identDistrib HasLaw.id
  have h₂ : IdentDistrib Prod.snd id standardPair (gaussianReal 0 1) :=
    measurePreserving_snd.hasLaw.identDistrib HasLaw.id
  have hi : IndepFun Prod.fst Prod.snd standardPair :=
    indepFun_prod measurable_id measurable_id
  exact ⟨hg, h₁.integral_eq.trans integral_id_gaussianReal,
    h₂.integral_eq.trans integral_id_gaussianReal,
    h₁.variance_eq.trans (by simp [variance_id_gaussianReal]),
    h₂.variance_eq.trans (by simp [variance_id_gaussianReal]),
    hi.covariance_eq_zero hg.fst.memLp_two hg.snd.memLp_two⟩

/-- The lower triangular factor produces the specified marginal variances
and correlation. This includes either perfect correlation. -/
theorem GaussianPair.correlate (h : GaussianPair μ X Y 1 1 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : |ρ| ≤ 1) :
    GaussianPair μ (fun ω ↦ √a * X ω)
      (fun ω ↦ √b * (ρ * X ω + √(1 - ρ ^ 2) * Y ω)) a b (√a * √b * ρ) := by
  have := h.gaussian.isProbabilityMeasure
  have hx := h.gaussian.fst.memLp_two
  have hy := h.gaussian.snd.memLp_two
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hr' : 0 ≤ 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  constructor
  · exact h.gaussian.map ((√a • A).prod (√b • (ρ • A + √(1 - ρ ^ 2) • B)))
  · rw [integral_const_mul, h.mean_left, mul_zero]
  · rw [integral_const_mul, integral_add ((hx.const_mul _).integrable one_le_two)
        ((hy.const_mul _).integrable one_le_two),
      integral_const_mul, integral_const_mul, h.mean_left, h.mean_right, mul_zero, mul_zero,
      add_zero, mul_zero]
  · rw [variance_const_mul, sq_sqrt ha, h.var_left, mul_one]
  · rw [variance_const_mul, variance_linear_pair hx hy, h.var_left, h.var_right, h.cov,
      sq_sqrt hb, sq_sqrt hr']
    ring
  · rw [covariance_const_mul_left, covariance_const_mul_right]
    have he := covariance_add_right hx (hx.const_mul ρ) (hy.const_mul √(1 - ρ ^ 2))
    simp only [Pi.add_def, covariance_const_mul_right, covariance_self hx.aemeasurable,
      h.var_left, h.cov] at he
    rw [he]
    ring

/-- Equality in law with the representation using independent standard
normals. The product of the standard deviations is the covariance scale. -/
theorem GaussianPair.represent (h : GaussianPair μ X Y a b c)
    (ha : 0 < a) (hb : 0 < b) (hr : ρ = c / (√a * √b)) :
    IdentDistrib (fun z : ℝ × ℝ ↦ (√a * z.1, √b * (ρ * z.1 + √(1 - ρ ^ 2) * z.2)))
      (fun ω ↦ (X ω, Y ω)) standardPair μ := by
  have hρ : |ρ| ≤ 1 := hr.symm ▸ h.abs_corr_le ha hb
  have ht := standardPair_gaussianPair.correlate ha.le hb.le hρ
  rw [show √a * √b * ρ = c by rw [hr, mul_div_cancel₀ _ (by positivity)]] at ht
  exact ht.identDistrib h

/-- The standardized product has the law used in the exponential moment
and moderate deviation calculations. -/
theorem GaussianPair.product_identDistrib (h : GaussianPair μ X Y a b c)
    (ha : 0 < a) (hb : 0 < b) (hr : ρ = c / (√a * √b)) :
    IdentDistrib (standardizedProduct ρ)
      (fun ω ↦ (X ω * Y ω / (√a * √b) - ρ) / √(1 + ρ ^ 2)) standardPair μ := by
  let f : ℝ × ℝ → ℝ := fun z ↦ (z.1 * z.2 / (√a * √b) - ρ) / √(1 + ρ ^ 2)
  have he := (h.represent ha hb hr).comp (show Measurable f by unfold f; fun_prop)
  have heq : f ∘ (fun z : ℝ × ℝ ↦ (√a * z.1, √b * (ρ * z.1 + √(1 - ρ ^ 2) * z.2))) =
      standardizedProduct ρ := by
    funext z
    simp only [f, Function.comp_apply, standardizedProduct, gaussianProduct]
    field_simp
  rw [heq] at he
  exact he

/-- Degenerate marginals give an almost surely zero product. -/
theorem GaussianPair.product_zero (h : GaussianPair μ X Y a b c) (hv : √a * √b = 0) :
    ∀ᵐ ω ∂μ, X ω * Y ω = 0 := by
  have := h.gaussian.isProbabilityMeasure
  rcases mul_eq_zero.mp hv with ha | hb
  · have hvx : Var[X; μ] = 0 := le_antisymm
      (h.var_left.trans_le (Real.sqrt_eq_zero'.mp ha)) (variance_nonneg _ _)
    filter_upwards [ae_eq_integral_of_variance_eq_zero h.gaussian.fst.memLp_two hvx] with ω he
    rw [he, h.mean_left, zero_mul]
  · have hvy : Var[Y; μ] = 0 := le_antisymm
      (h.var_right.trans_le (Real.sqrt_eq_zero'.mp hb)) (variance_nonneg _ _)
    filter_upwards [ae_eq_integral_of_variance_eq_zero h.gaussian.snd.memLp_two hvy] with ω he
    rw [he, h.mean_right, mul_zero]

end ELU
