/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.GaussianTaylor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Variance derivatives and Gaussian replacement

The heat equation identifies the quadratic coefficient in a spatial
displacement with the first derivative in variance. Integrating the
Gaussian jump first avoids a truncation of that jump.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
namespace ELU

/-- The standardized argument as a function of variance. -/
theorem gaussian_argument_deriv (s : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ s / Real.sqrt u) (-(s / Real.sqrt t) / (2*t)) t := by
  have h := Real.sqrt_pos.mpr ht
  convert (hasDerivAt_const t s).fun_div (Real.hasDerivAt_sqrt ht.ne') h.ne' using 1
  field_simp
  rw [Real.sq_sqrt ht.le]
  ring

/-- Derivative of the Gaussian CDF in its variance parameter. -/
noncomputable def gaussianHeatRate (s t : ℝ) :=
  let z := s / Real.sqrt t
  (-z) * gaussianPDFReal 0 1 z / (2*t)

/-- Differentiating in the variance gives the quadratic coefficient. -/
theorem gaussianHeat_deriv (s : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (gaussianHeat s) (gaussianHeatRate s t) t := by
  convert (gaussian_cdf_deriv (s / Real.sqrt t)).comp t (gaussian_argument_deriv s ht) using 1
  · rfl
  unfold gaussianHeatRate
  ring

/-- The second variance derivative, for positive variance only. -/
theorem gaussianHeatRate_deriv (s : ℝ) {t : ℝ} (ht : 0 < t) :
    let z := s / Real.sqrt t
    HasDerivAt (gaussianHeatRate s) (z * (3-z^2) * gaussianPDFReal 0 1 z / (4*t^2)) t := by
  intro z
  have h := (gaussian_density_second_deriv z).comp t (gaussian_argument_deriv s ht)
  convert h.fun_div ((hasDerivAt_id' t).const_mul 2) (by change 2*t ≠ 0; positivity) using 1
  · rfl
  simp only [Function.comp_apply, z]
  field_simp
  ring

/-- Uniform control of the second derivative on a half-line of variances. -/
theorem gaussianHeatRate_bound (s : ℝ) {r t : ℝ} (hr : 0 < r) (ht : r ≤ t) :
    let z := s / Real.sqrt t
    |z * (3-z^2) * gaussianPDFReal 0 1 z / (4*t^2)| ≤ 12 / r^2 := by
  intro z
  have h1 : |z| ≤ 1+z^2 :=
    abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (z-1), sq_nonneg (z+1)])
  have h2 : |3-z^2| ≤ 3*(1+z^2) := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg z])
  have h3 : |z| * |3-z^2| ≤ 3 * (1+z^2)^2 :=
    (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hp := hr.trans_le ht
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
    abs_of_pos (by positivity : 0 < 4*t^2), show 12 / r^2 = 48 / (4*r^2) by ring]
  refine div_le_div₀ (by norm_num) ?_ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le ht 2) (by norm_num))
  apply le_trans (mul_le_mul_of_nonneg_right h3 (gaussianPDFReal_nonneg _ _ _))
  rw [mul_assoc]
  linarith only [gaussian_density_decay z]

/-- Gaussian replacement after subtracting the matched quadratic term.
The bound is quadratic in the added variance a, including a = 0. -/
theorem integral_gaussianResidual_bound {r t a : ℝ} (ht : 0 < t) (hr : r ≤ t)
    (ha : 0 ≤ a) (s l : ℝ) :
    |∫ y, gaussianResidual s t l (gaussianQuadratic r (s,t)) y ∂gaussianReal 0 a.toNNReal| ≤
      12 / t^2 * a^2 := by
  rw [integral_gaussianResidual _ _ _ _ _ ht ha,
    show gaussianQuadratic r (s,t) = gaussianHeatRate s t by
      simp [gaussianQuadratic, gaussianHeatRate, max_eq_left hr]]
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  have hlt : t < t+a := by linarith
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (gaussianHeat s) (gaussianHeatRate s) hlt
    (fun x hx ↦ (gaussianHeat_deriv s (ht.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ gaussianHeat_deriv s (ht.trans hx.1))
  rw [add_sub_cancel_left, eq_div_iff h.ne'] at he
  let J (x : ℝ) := let z := s / Real.sqrt x
                   z * (3-z^2) * gaussianPDFReal 0 1 z / (4*x^2)
  obtain ⟨w,hw,hw'⟩ := exists_hasDerivAt_eq_slope (gaussianHeatRate s) J hu.1
    (fun x hx ↦ (gaussianHeatRate_deriv s (ht.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ gaussianHeatRate_deriv s (ht.trans hx.1))
  rw [eq_div_iff (sub_pos.mpr hu.1).ne'] at hw'
  rw [← he, ← sub_mul, ← hw', abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hu.1),
    abs_of_pos h, sq a, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (gaussianHeatRate_bound s ht hw.1.le) (by linarith [hu.2])
      (sub_nonneg.mpr hu.1.le) (by positivity)) ha

end ELU
