/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Concentration.GaussianSquareTail
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian coordinate tails

On the upper half-line starting at x, compare the standard Gaussian
density to a Gaussian density with mean x. Integrating and reflecting
the bound gives a two-sided inequality. Scaling covers variance zero.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace ELU

/-- A pointwise comparison with the translated Gaussian density on the
upper tail. -/
theorem gaussianPDF_upper_compare {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    gaussianPDFReal 0 1 y ≤ exp (-(x ^ 2) / 2) * gaussianPDFReal x 1 y := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_left_comm (exp _), ← exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hy)]

/-- Integrating the density comparison on the upper tail. -/
theorem gaussian_standard_upper_tail {x : ℝ} (hx : 0 ≤ x) :
    (gaussianReal 0 1).real (Set.Ici x) ≤ exp (-(x ^ 2) / 2) := by
  have h0 := integrable_gaussianPDFReal 0 1
  have h := (integrable_gaussianPDFReal x 1).const_mul (exp (-(x ^ 2) / 2))
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal
    (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  refine (setIntegral_mono_on h0.integrableOn h.integrableOn measurableSet_Ici
    (fun _ hy ↦ gaussianPDF_upper_compare hx hy)).trans ?_
  refine (setIntegral_le_integral h (ae_of_all _ fun y ↦
    mul_nonneg (exp_pos _).le (gaussianPDFReal_nonneg _ _ y))).trans ?_
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ one_ne_zero, mul_one]

/-- Both standard Gaussian tails, including equality at the threshold. -/
theorem gaussian_standard_abs_tail {x : ℝ} (hx : 0 ≤ x) :
    (gaussianReal 0 1).real {y | x ≤ |y|} ≤ 2 * exp (-(x ^ 2) / 2) := by
  let ν := gaussianReal 0 1
  have he : {y : ℝ | x ≤ |y|} = Set.Ici x ∪ ((fun y ↦ -y) ⁻¹' Set.Ici x) := by
    ext y
    simp only [Set.mem_ofPred_eq, le_abs, Set.mem_union, Set.mem_preimage, Set.mem_Ici]
  have hs : ν.real ((fun y ↦ -y) ⁻¹' Set.Ici x) = ν.real (Set.Ici x) := by
    unfold ν
    rw [measureReal_def, ← Measure.map_apply measurable_neg measurableSet_Ici,
      gaussianReal_map_neg, neg_zero]
    rfl
  rw [he, two_mul]
  refine (measureReal_union_le _ _).trans ?_
  rw [hs]
  exact add_le_add (gaussian_standard_upper_tail hx) (gaussian_standard_upper_tail hx)

/-- A centered Gaussian with variance at most C, allowing variance zero.
The denominator is the supplied bound, which must be positive. -/
theorem gaussian_abs_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (h : HasGaussianLaw X μ) (hm : μ[X] = 0) {C x : ℝ} (hc : 0 < C)
    (hv : Var[X; μ] ≤ C) (hx : 0 ≤ x) :
    μ.real {ω | x ≤ |X ω|} ≤ 2 * exp (-(x ^ 2) / (2 * C)) := by
  have he : μ.real {ω | x ≤ |X ω|} =
      (gaussianReal 0 1).real {y | x ≤ |√(Var[X; μ]) * y|} := by
    have hs : MeasurableSet {y : ℝ | x ≤ |y|} := measurableSet_le measurable_const (by fun_prop)
    change μ.real (X ⁻¹' {y : ℝ | x ≤ |y|}) = _
    rw [measureReal_def, ← Measure.map_apply_of_aemeasurable h.aemeasurable hs,
      centered_gaussian_map h hm rfl, Measure.map_apply (by fun_prop) hs]
    rfl
  rw [he]
  have hb := gaussian_standard_abs_tail (div_nonneg hx (Real.sqrt_nonneg C))
  rw [div_pow, Real.sq_sqrt hc.le, ← neg_div, div_div, mul_comm C] at hb
  refine le_trans (measureReal_mono ?_) hb
  intro y hy
  change x ≤ |√(Var[X; μ]) * y| at hy
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hy
  exact (div_le_iff₀' (Real.sqrt_pos.mpr hc)).mpr (hy.trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hv) (abs_nonneg y)))

end ELU
