/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Fourier.FejerSmoothing
public import ELU.Analysis.Fourier.CharacteristicSine
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Distribution comparison after Fejér smoothing

A bound on the characteristic function difference divided by frequency
only needs to hold up to the cutoff. An integrable majorant on the real
line gives a uniform bound at every spatial location.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Set Filter
namespace ELU

variable (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {T : ℝ} {g : ℝ → ℝ}

omit [IsProbabilityMeasure μ] in
/-- Express the wave average in terms of the sine of the translated observation. -/
theorem integral_fejerWave (T x u : ℝ) :
    (∫ y, fejerWave (T * (x - y)) u ∂μ) =
      (1 - u) * (∫ y, sin (T * u * (x - y)) ∂μ) / u := by
  simp only [fejerWave, show ∀ y, u * (T * (x - y)) = T * u * (x - y) from fun _ ↦ by ring,
    integral_div, integral_const_mul]

/-- Pointwise bound for the frequency integrand. -/
theorem integral_fejerWave_error (ht : 0 < T)
    (h : ∀ t ∈ Ioc 0 T, ‖charFun μ t - charFun ν t‖ ≤ t * g t)
    (x : ℝ) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    |(∫ y, fejerWave (T * (x - y)) u ∂μ) - ∫ y, fejerWave (T * (x - y)) u ∂ν| ≤
      T * g (T * u) := by
  have he := (abs_integral_shifted_sin_sub_le μ ν (T * u) x).trans
    (h _ ⟨mul_pos ht hu.1, mul_le_of_le_one_right ht.le hu.2⟩)
  rw [integral_fejerWave, integral_fejerWave, ← sub_div, ← mul_sub,
    abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2), abs_of_pos hu.1,
    div_le_iff₀ hu.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hu.1.le)).trans
    (he.trans_eq (by ring))

/-- The normalization from changing the frequency scale cancels. -/
theorem integral_scaled_majorant_le (hg : Integrable g) (hn : ∀ t, 0 ≤ g t)
    (ht : 0 < T) :
    (∫ u in Ioc (0 : ℝ) 1, T * g (T * u)) ≤ ∫ t, g t := by
  refine (setIntegral_le_integral ((hg.comp_mul_left' ht.ne').const_mul T)
    (Eventually.of_forall fun u ↦ mul_nonneg ht.le (hn _))).trans_eq ?_
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ht),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

/-- The bound for two laws smoothed at the same scale. -/
theorem fejer_cdf_error (hi : Integrable id μ) (hj : Integrable id ν)
    (ht : 0 < T) (hg : Integrable g) (hn : ∀ t, 0 ≤ g t)
    (h : ∀ t ∈ Ioc 0 T, ‖charFun μ t - charFun ν t‖ ≤ t * g t) (x : ℝ) :
    |cdf (fejerLaw.map (fun y ↦ y / T) ∗ μ) x -
      cdf (fejerLaw.map (fun y ↦ y / T) ∗ ν) x| ≤ (∫ t, g t) / fejerMass := by
  have h₁ := (integrable_fejerWave_prod μ hi T x).integral_prod_right
  have h₂ := (integrable_fejerWave_prod ν hj T x).integral_prod_right
  rw [fejer_smoothing_cdf μ hi ht, fejer_smoothing_cdf ν hj ht,
    add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos fejerMass_pos]
  refine div_le_div_of_nonneg_right ?_ fejerMass_pos.le
  rw [← integral_sub h₁ h₂]
  refine abs_integral_le_integral_abs.trans (le_trans ?_ (integral_scaled_majorant_le hg hn ht))
  refine integral_mono_ae (h₁.sub h₂).abs
    ((hg.comp_mul_left' ht.ne').const_mul T).integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact integral_fejerWave_error μ ν ht h x hu

end ELU
