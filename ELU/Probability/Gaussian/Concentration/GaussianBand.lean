/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.Tails.GaussianRelativeInterval

/-!
# Absolute and relative bounds for Gaussian threshold bands
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Real
namespace ELU

variable {v w q α : ℝ}

/-- A one-sided boundary band for a Gaussian with arbitrary mean. -/
theorem gaussian_boundary_band (m δ : ℝ) (hv : 0 < v) (hw : 0 < w) (ha : 0 < α)
    (hq : 3 * w ≤ q * √v) :
    (gaussianReal m v.toNNReal).real {x | |x - δ| ≤ w} ≤ min q
      (α * (gaussianReal m v.toNNReal).real {x | δ ≤ |x|} + (1 + α⁻¹) * q ^ 2) := by
  have hs := sqrt_pos.mpr hv
  have he : (gaussianReal 0 1).map (fun z ↦ m + √v * z) = gaussianReal m v.toNNReal := by
    rw [← Function.comp_def (m + ·) (fun z ↦ √v * z), ← Measure.map_map (by fun_prop)
      (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_const_add,
      mul_one, mul_zero, zero_add, Real.toNNReal_of_nonneg hv.le]
    congr 1
    apply NNReal.eq; exact sq_sqrt hv.le
  let a := (δ - 2*w - m) / √v
  let b := (δ + w - m) / √v
  have hab : a < b := (div_lt_div_iff_of_pos_right hs).mpr (by linarith)
  have hbq : b - a ≤ q := by
    unfold a b
    rw [← sub_div, div_le_iff₀ hs]
    linarith only [hq]
  have h₁ : (gaussianReal m v.toNNReal).real {x | |x - δ| ≤ w} ≤
      (gaussianReal 0 1).real (Ioc a b) := by
    rw [← he, measureReal_def, Measure.map_apply (by fun_prop)
      (show MeasurableSet {x : ℝ | |x - δ| ≤ w} from
        measurableSet_le (measurable_id.sub_const δ).norm measurable_const)]
    simp only [← measureReal_def]
    refine measureReal_mono ?_
    intro x hx
    change |m + √v * x - δ| ≤ w at hx
    rw [abs_le] at hx
    exact ⟨(div_lt_iff₀ hs).mpr (by linarith), (le_div_iff₀ hs).mpr (by linarith)⟩
  have h₂ : (gaussianReal 0 1).real (Ioi b) ≤
      (gaussianReal m v.toNNReal).real {x | δ ≤ |x|} := by
    rw [← he, measureReal_def, measureReal_def, Measure.map_apply (by fun_prop)
      (show MeasurableSet {x : ℝ | δ ≤ |x|} from
          measurableSet_le measurable_const measurable_id.norm)]
    simp only [← measureReal_def]
    refine measureReal_mono ?_
    intro x hx
    have hx' := (div_lt_iff₀ hs).mp (show (δ + w - m) / √v < x from hx)
    exact le_trans (by linarith : δ ≤ m + √v * x) (le_abs_self _)
  exact (h₁.trans (gaussian_relative_interval hab ha)).trans
    (min_le_min hbq (add_le_add (mul_le_mul_of_nonneg_left h₂ ha.le)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hab.le) hbq 2)
        (by positivity))))

/-- Either sign of the observed value may meet the threshold. -/
theorem gaussian_absolute_band (m δ : ℝ) (hv : 0 < v) (hw : 0 < w) (ha : 0 < α)
    (hq : 3 * w ≤ q * √v) :
    (gaussianReal m v.toNNReal).real {x | |(|x| - δ)| ≤ w} ≤ 2 * min q
      (α * (gaussianReal m v.toNNReal).real {x | δ ≤ |x|} + (1 + α⁻¹) * q ^ 2) := by
  have hneg := gaussian_boundary_band (-m) δ hv hw ha hq
  rw [← gaussianReal_map_neg, measureReal_def, measureReal_def,
    Measure.map_apply measurable_neg (show MeasurableSet {x : ℝ | |x - δ| ≤ w} from
      measurableSet_le (measurable_id.sub_const δ).norm measurable_const),
      Measure.map_apply measurable_neg
        (show MeasurableSet {x : ℝ | δ ≤ |x|} from
          measurableSet_le measurable_const measurable_id.norm)] at hneg
  have he : (fun x : ℝ ↦ -x) ⁻¹' {x | δ ≤ |x|} = {x | δ ≤ |x|} := by ext; simp
  rw [he, ← measureReal_def, ← measureReal_def] at hneg
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (gaussian_boundary_band m δ hv hw ha hq) hneg))
  intro x hx
  change |(|x| - δ)| ≤ w at hx
  rcases le_total 0 x with hp | hp
  · rw [abs_of_nonneg hp] at hx
    exact Or.inl hx
  rw [abs_of_nonpos hp] at hx
  exact Or.inr hx

end ELU
