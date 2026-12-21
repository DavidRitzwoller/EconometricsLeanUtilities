/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Distributions.CdfTail
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith

/-!
# Standardization of real distribution functions and Gaussian tail bounds
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Real
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {m σ v r : ℝ}

/-- The same threshold comparison in the original and standardized units. -/
theorem cdf_standardize (hx : AEMeasurable X μ) (m : ℝ) (hs : 0 < σ) (x : ℝ) :
    cdf (μ.map X) x =
      cdf (μ.map (fun ω ↦ (X ω - m) / σ)) ((x - m) / σ) := by
  have hy := (hx.sub_const m).div_const σ
  have := (Measure.isProbabilityMeasure_map_iff hx).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff hy).mpr inferInstance
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hx measurableSet_Iic,
    Measure.map_apply_of_aemeasurable hy measurableSet_Iic]
  congr 2
  ext ω
  change X ω ≤ x ↔ (X ω - m) / σ ≤ (x - m) / σ
  rw [div_le_div_iff_of_pos_right hs, sub_le_sub_iff_right]

/-- Standard normal representation of a nondegenerate Gaussian CDF. -/
theorem gaussian_cdf_standardize (m : ℝ) (hv : 0 < v) (x : ℝ) :
    cdf (gaussianReal m v.toNNReal) x = cdf (gaussianReal 0 1) ((x - m) / √v) := by
  have hs := sqrt_pos.mpr hv
  have he : (gaussianReal 0 1).map (fun z ↦ m + √v * z) = gaussianReal m v.toNNReal := by
    rw [← Function.comp_def (m + ·) (fun z ↦ √v * z), ← Measure.map_map (by fun_prop)
      (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_const_add,
      mul_one, mul_zero, zero_add, Real.toNNReal_of_nonneg hv.le]
    congr 1
    apply NNReal.eq; exact sq_sqrt hv.le
  rw [← he, cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2
  ext z
  change m + √v * z ≤ x ↔ z ≤ (x - m) / √v
  rw [le_div_iff₀ hs, le_sub_iff_add_le, mul_comm z, add_comm]

/-- Undo standardization, retaining the same uniform error bound. -/
theorem gaussian_cdf_error_of_standardized (hx : AEMeasurable X μ) (hv : 0 < v)
    (h : ∀ y, |cdf (μ.map (fun ω ↦ (X ω - m) / √v)) y - cdf (gaussianReal 0 1) y| ≤ r)
    (x : ℝ) : |cdf (μ.map X) x - cdf (gaussianReal m v.toNNReal) x| ≤ r := by
  rw [cdf_standardize hx m (sqrt_pos.mpr hv), gaussian_cdf_standardize m hv]
  exact h _

/-- Uniform two-sided tail comparison on the original probability space. -/
theorem gaussian_tail_error_of_standardized (hx : AEMeasurable X μ) (hv : 0 < v)
    (h : ∀ y, |cdf (μ.map (fun ω ↦ (X ω - m) / √v)) y - cdf (gaussianReal 0 1) y| ≤ r)
    (δ : ℝ) :
    |μ.real {ω | δ ≤ |X ω|} - (gaussianReal m v.toNNReal).real {z | δ ≤ |z|}| ≤ 2 * r := by
  have := (Measure.isProbabilityMeasure_map_iff hx).mpr inferInstance
  have ht := abs_tail_error_of_cdf (gaussian_cdf_error_of_standardized hx hv h) δ
  rw [measureReal_def, Measure.map_apply_of_aemeasurable hx
    (measurableSet_le measurable_const
      (show Measurable (fun z : ℝ ↦ |z|) by fun_prop))] at ht
  exact ht

end ELU
