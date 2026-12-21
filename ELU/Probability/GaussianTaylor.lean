/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.ConvolutionSmoothing
public import ELU.Probability.GaussianScale
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import ELU.Analysis.TaylorCubic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Taylor bounds for the Gaussian distribution function -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
namespace ELU

/-- The derivative of the standard normal distribution function. -/
theorem gaussian_cdf_deriv (x : ℝ) :
    HasDerivAt (fun z ↦ cdf (gaussianReal 0 1) z) (gaussianPDFReal 0 1 x) x := by
  have hi := integrable_gaussianPDFReal 0 1
  have hc : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
  have he (z : ℝ) : cdf (gaussianReal 0 1) z = ∫ t in Iic z, gaussianPDFReal 0 1 t := by
    rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
        (fun t _ ↦ gaussianPDFReal_nonneg 0 1 t))]
  have eq : (fun z ↦ cdf (gaussianReal 0 1) z) =
      fun z ↦ (∫ t in x..z, gaussianPDFReal 0 1 t) + cdf (gaussianReal 0 1) x := by
    funext z
    rw [he, he, ← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,
      sub_add_cancel]
  rw [eq]
  exact (intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

/-- First derivative of the standard normal density. -/
theorem gaussian_density_deriv (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  convert (((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹) using 1
  norm_num
  ring

/-- Second derivative of the standard normal density. -/
theorem gaussian_density_second_deriv (x : ℝ) :
    HasDerivAt (fun t ↦ -t * gaussianPDFReal 0 1 t)
      ((x^2 - 1) * gaussianPDFReal 0 1 x) x := by
  convert (hasDerivAt_id' x).neg.mul (gaussian_density_deriv x) using 1
  simp only [Pi.neg_apply]
  ring

/-- The normalizing constant of the standard density is at most one. -/
theorem gaussian_peak_le_one : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))

/-- A polynomial envelope for the Gaussian density. -/
theorem gaussian_density_decay (x : ℝ) :
    (1+x^2)^2 * gaussianPDFReal 0 1 x ≤ 16 := by
  have hx : 1+x^2 ≤ 4 * Real.exp (x^2/4) := by linarith [Real.add_one_le_exp (x^2/4)]
  have hs := pow_le_pow_left₀ (by positivity) hx 2
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, show x^2/4 + x^2/4 = x^2/2 by ring] at hs
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_div, Real.exp_neg]
  rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (by positivity) gaussian_peak_le_one).trans (by linarith only [hs])

/-- Inverse quadratic envelope for the third derivative of the CDF. -/
theorem gaussian_third_decay (x : ℝ) :
    (1+x^2) * |(x^2-1) * gaussianPDFReal 0 1 x| ≤ 16 := by
  rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), ← mul_assoc]
  apply le_trans _ (gaussian_density_decay x)
  refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg _ _ _)
  rw [sq (1+x^2)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr (by constructor <;> nlinarith [sq_nonneg x]))
    (by positivity)

/-- Linear coefficient for a displacement of the threshold by minus the jump.
The variance floor r makes this a globally bounded function for r positive. -/
noncomputable def gaussianLinear (r : ℝ) (z : ℝ × ℝ) :=
  -gaussianPDFReal 0 1 (z.1 / Real.sqrt (max z.2 r)) / Real.sqrt (max z.2 r)

/-- Quadratic coefficient, equal to the variance derivative above the floor. -/
noncomputable def gaussianQuadratic (r : ℝ) (z : ℝ × ℝ) :=
  let u := max z.2 r
  let x := z.1 / Real.sqrt u
  (-x) * gaussianPDFReal 0 1 x / (2*u)

/-- The linear coefficient is bounded and measurable even off the region
where the variance exceeds the floor. -/
theorem gaussianLinear_bounded {r : ℝ} (hr : 0 < r) :
    Measurable (gaussianLinear r) ∧ ∃ b, ∀ z, ‖gaussianLinear r z‖ ≤ b := by
  have hc : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
  refine ⟨?_, 1 / Real.sqrt r, ?_⟩
  · unfold gaussianLinear
    fun_prop
  intro z
  have hd (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num)))).trans
        gaussian_peak_le_one
  rw [Real.norm_eq_abs, gaussianLinear, abs_div, abs_neg,
    abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div₀ zero_le_one (hd _) (Real.sqrt_pos.mpr hr)
    (Real.sqrt_le_sqrt (le_max_right _ _))

/-- The quadratic coefficient is bounded and measurable at every state. -/
theorem gaussianQuadratic_bounded {r : ℝ} (hr : 0 < r) :
    Measurable (gaussianQuadratic r) ∧ ∃ b, ∀ z, ‖gaussianQuadratic r z‖ ≤ b := by
  have hc : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
  refine ⟨?_, 1 / (2*r), ?_⟩
  · unfold gaussianQuadratic
    fun_prop
  intro z
  have hp := hr.trans_le (le_max_right z.2 r)
  unfold gaussianQuadratic
  dsimp only
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
    abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), abs_of_pos (by positivity : 0 < 2*max z.2 r)]
  exact div_le_div₀ zero_le_one ((gaussian_density_weight _).trans gaussian_peak_le_one)
    (by positivity)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))

/-- Exact cubic remainder for any jump. The intermediate point is local
to this equality and is never integrated. -/
theorem gaussianResidual_taylor {r t : ℝ} (ht : 0 < t) (hr : r ≤ t) (s y : ℝ) :
    ∃ z ∈ uIcc (s / Real.sqrt t) ((s-y) / Real.sqrt t),
      gaussianResidual s t (gaussianLinear r (s,t)) (gaussianQuadratic r (s,t)) y =
        ((z^2-1) * gaussianPDFReal 0 1 z) * (-y / Real.sqrt t)^3 / 6 := by
  obtain ⟨z,hz,he⟩ := taylor_cubic_remainder gaussian_cdf_deriv gaussian_density_deriv
    gaussian_density_second_deriv (s / Real.sqrt t) ((s-y) / Real.sqrt t)
  refine ⟨z,hz,?_⟩
  unfold gaussianResidual gaussianHeat gaussianLinear gaussianQuadratic
  simp only [max_eq_left hr]
  rw [show (s-y)/Real.sqrt t - s/Real.sqrt t = -y/Real.sqrt t by ring] at he
  rw [← he, div_pow (-y) _ 2, Real.sq_sqrt ht.le]
  ring

/-- Localized cubic bound. Here a is the reference distance in standard
deviations. Take a = 0 for the uniform estimate. -/
theorem gaussianResidual_local {r t s y a : ℝ} (ht : 0 < t) (hr : r ≤ t)
    (hy : |y| ≤ Real.sqrt t) (ha : |a| ≤ 2 * |s / Real.sqrt t|) :
    |gaussianResidual s t (gaussianLinear r (s,t)) (gaussianQuadratic r (s,t)) y| ≤
      24 / (1 + a^2) * |y / Real.sqrt t|^3 := by
  obtain ⟨z,hz,he⟩ := gaussianResidual_taylor ht hr s y
  have hdist := abs_sub_left_of_mem_uIcc hz
  rw [show (s-y)/Real.sqrt t - s/Real.sqrt t = -(y/Real.sqrt t) by ring,
    abs_neg, abs_div, abs_of_pos (Real.sqrt_pos.mpr ht)] at hdist
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hdist.trans
    ((div_le_one (Real.sqrt_pos.mpr ht)).mpr hy)) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at h1
  rw [sq_abs, mul_pow, sq_abs] at h2
  have h3 : 1 + a^2 ≤ 9 * (1 + z^2) := by
    nlinarith only [h1,h2,sq_nonneg (2*z-s/Real.sqrt t),sq_nonneg z]
  have hb : |(z^2-1) * gaussianPDFReal 0 1 z| / 6 ≤ 24 / (1+a^2) := by
    apply (le_div_iff₀ (by positivity : 0 < 1+a^2)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right h3 (abs_nonneg ((z^2-1) * gaussianPDFReal 0 1 z)),
      gaussian_third_decay z]
  rw [he, abs_div, abs_mul, abs_pow, neg_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 6),
    ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

end ELU
