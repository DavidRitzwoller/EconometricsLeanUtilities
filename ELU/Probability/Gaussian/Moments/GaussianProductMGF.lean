/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Exponential moments of a correlated Gaussian product

Condition on the first of two independent standard Gaussian variables.
The remaining integral is an exponential moment of a Gaussian square.
The moment domain is explicit and includes perfect correlations.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace ELU

/-- An independent pair of standard real Gaussian coordinates. -/
noncomputable abbrev standardPair : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- Product of two standard Gaussian coordinates with correlation ρ when
the underlying pair has law `standardPair` and the absolute correlation is at most one. -/
noncomputable def gaussianProduct (ρ : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.1 * (ρ * z.1 + √(1 - ρ ^ 2) * z.2)

/-- Center and divide by the standard deviation of the product. -/
noncomputable def standardizedProduct (ρ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (gaussianProduct ρ z - ρ) / √(1 + ρ ^ 2)

/-- Gaussian square integral throughout its finite domain. -/
theorem integral_exp_sq_standard {u : ℝ} (hu : 0 < 1 - 2 * u) :
    ∫ x, exp (u * x ^ 2) ∂gaussianReal 0 1 = (√(1 - 2 * u))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by simp)]
  have he (x : ℝ) : -(x ^ 2) / 2 + u * x ^ 2 = -((1 - 2 * u) / 2) * x ^ 2 := by ring
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, mul_assoc,
    ← exp_add, he]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_inv]
  congr 1
  field_simp

/-- In particular these moments represent integrals of integrable functions. -/
theorem integrable_exp_sq_standard {u : ℝ} (hu : 0 < 1 - 2 * u) :
    Integrable (fun x ↦ exp (u * x ^ 2)) (gaussianReal 0 1) := by
  by_contra h
  have he := integral_exp_sq_standard hu
  rw [integral_undef h] at he
  exact (by positivity : 0 < (√(1 - 2 * u))⁻¹).ne he

/-- Integrate out the second coordinate at a fixed value of the first. -/
theorem gaussianProduct_conditional {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (t x : ℝ) :
    Integrable (fun y ↦ exp (t * gaussianProduct ρ (x, y))) (gaussianReal 0 1) ∧
    ∫ y, exp (t * gaussianProduct ρ (x, y)) ∂gaussianReal 0 1 =
      exp ((t * ρ + (1 - ρ ^ 2) * t ^ 2 / 2) * x ^ 2) := by
  let a := t * x * √(1 - ρ ^ 2)
  have he (y : ℝ) :
      exp (t * gaussianProduct ρ (x, y)) = exp (t * ρ * x ^ 2) * exp (a * y) := by
    rw [← exp_add]
    unfold gaussianProduct a
    congr 1
    ring
  simp only [he]
  refine ⟨(integrable_exp_mul_gaussianReal a).const_mul _, ?_⟩
  rw [integral_const_mul]
  change exp _ * mgf (fun y ↦ y) (gaussianReal 0 1) a = _
  rw [mgf_fun_id_gaussianReal, ← exp_add]
  simp only [a, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hρ), NNReal.coe_one]
  congr 1
  ring

/-- Moment generating function of the uncentered product of two standard
Gaussian variables of any correlation in the closed unit interval in absolute value. -/
theorem mgf_gaussianProduct {ρ t : ℝ} (hρ : ρ ^ 2 ≤ 1)
    (ht : 0 < 1 - 2 * ρ * t - (1 - ρ ^ 2) * t ^ 2) :
    mgf (gaussianProduct ρ) standardPair t =
      (√(1 - 2 * ρ * t - (1 - ρ ^ 2) * t ^ 2))⁻¹ := by
  let u := t * ρ + (1 - ρ ^ 2) * t ^ 2 / 2
  have he : 1 - 2 * u = 1 - 2 * ρ * t - (1 - ρ ^ 2) * t ^ 2 := by unfold u; ring
  have hu : 0 < 1 - 2 * u := he.symm ▸ ht
  have hi : Integrable (fun z ↦ exp (t * gaussianProduct ρ z)) standardPair := by
    unfold standardPair
    refine (integrable_prod_iff (by unfold gaussianProduct; fun_prop)).mpr
      ⟨ae_of_all _ fun x ↦ (gaussianProduct_conditional hρ t x).1, ?_⟩
    simp only [Real.norm_eq_abs, abs_of_pos (exp_pos _),
      fun x ↦ (gaussianProduct_conditional hρ t x).2]
    exact integrable_exp_sq_standard hu
  unfold mgf standardPair
  rw [integral_prod _ hi]
  simp only [fun x ↦ (gaussianProduct_conditional hρ t x).2]
  rw [← he]
  exact integral_exp_sq_standard hu

/-- Exact moment formula after centering and scaling. -/
theorem mgf_standardizedProduct {ρ t : ℝ} (hρ : ρ ^ 2 ≤ 1)
    (ht : 0 < 1 - 2 * ρ * (t / √(1 + ρ ^ 2)) -
      (1 - ρ ^ 2) * (t / √(1 + ρ ^ 2)) ^ 2) :
    let u := t / √(1 + ρ ^ 2)
    mgf (standardizedProduct ρ) standardPair t =
      exp (-ρ * u) * (√(1 - 2 * ρ * u - (1 - ρ ^ 2) * u ^ 2))⁻¹ := by
  intro u
  have he (z : ℝ × ℝ) : exp (t * standardizedProduct ρ z) =
      exp (-ρ * u) * exp (u * gaussianProduct ρ z) := by
    rw [← exp_add]
    unfold standardizedProduct u
    congr 1
    ring
  rw [← mgf_gaussianProduct hρ ht]
  simp only [mgf, he, integral_const_mul, u]

/-- The same domain guarantees actual exponential integrability. -/
theorem integrable_standardizedProduct {ρ t : ℝ} (hρ : ρ ^ 2 ≤ 1)
    (ht : 0 < 1 - 2 * ρ * (t / √(1 + ρ ^ 2)) -
      (1 - ρ ^ 2) * (t / √(1 + ρ ^ 2)) ^ 2) :
    Integrable (fun z ↦ exp (t * standardizedProduct ρ z)) standardPair := by
  rw [← mgf_pos_iff, mgf_standardizedProduct hρ ht]
  exact mul_pos (exp_pos _) (inv_pos.mpr (sqrt_pos.mpr ht))

/-- Exact log moment function of a standardized Gaussian product. -/
theorem cgf_standardizedProduct {ρ t : ℝ} (hρ : ρ ^ 2 ≤ 1)
    (ht : 0 < 1 - 2 * ρ * (t / √(1 + ρ ^ 2)) -
      (1 - ρ ^ 2) * (t / √(1 + ρ ^ 2)) ^ 2) :
    let u := t / √(1 + ρ ^ 2)
    cgf (standardizedProduct ρ) standardPair t =
      -ρ * u - log (1 - 2 * ρ * u - (1 - ρ ^ 2) * u ^ 2) / 2 := by
  intro u
  rw [cgf, mgf_standardizedProduct hρ ht, log_mul (exp_pos _).ne'
    (inv_pos.mpr (sqrt_pos.mpr ht)).ne', log_exp, log_inv, log_sqrt ht.le]
  rfl

end ELU
