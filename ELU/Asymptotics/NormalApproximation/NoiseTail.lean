/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.ConvolutionSmoothing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Removing smoothing noise by a probability bound

A fixed probability measure admits a finite central interval of mass
at least three quarters. After division by a positive frequency cutoff,
the price of removing the noise is proportional to the reciprocal cutoff.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
namespace ELU

/-- A quarter-tail bound suffices to remove independent smoothing noise. -/
theorem gaussian_remove_noise_of_tail (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {d R : ℝ} (hd : 0 < d)
    (hp : ν.real {y | 4 * d < |y|} ≤ 1 / 4)
    (hs : ∀ t, |cdf (ν ∗ μ) t - cdf (ν ∗ gaussianReal 0 1) t| ≤ R) (x : ℝ) :
    |cdf μ x - cdf (gaussianReal 0 1) x| ≤ 2 * R + 16 * d := by
  have hm : MeasurableSet {y : ℝ | 4 * d < |y|} :=
    measurableSet_lt measurable_const measurable_id.norm
  refine gaussian_remove_noise_of_penalty μ ν hd
    ((integrable_const (2 : ℝ)).indicator hm) ?_ ?_ ?_ hs x
  · intro y
    simp only [Set.indicator]
    split <;> norm_num
  · intro y hy
    simp [Set.indicator, not_le.mp hy]
  · rw [integral_indicator_const _ hm, smul_eq_mul]
    linarith

/-- Every probability law has a finite positive central cutoff. -/
theorem exists_quarter_tail (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃ a : ℝ, 0 < a ∧ ν.real {y | a < |y|} ≤ 1 / 4 := by
  let f := fun y : ℝ ↦ |y|
  have hf : Measurable f := measurable_id.norm
  have : IsProbabilityMeasure (ν.map f) := (Measure.isProbabilityMeasure_map_iff
    hf.aemeasurable).mpr inferInstance
  obtain ⟨a, ha, hb⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_cdf_atTop (ν.map f)).eventually (lt_mem_nhds (by norm_num : (3 : ℝ) / 4 < 1)))).exists
  refine ⟨a, ha, ?_⟩
  have he : {y : ℝ | a < |y|} = (f ⁻¹' Iic a)ᶜ := by ext; simp [f]
  rw [he, probReal_compl_eq_one_sub (hf measurableSet_Iic)]
  rw [cdf_eq_real, measureReal_def, Measure.map_apply hf measurableSet_Iic] at hb
  rw [measureReal_def]
  linarith

/-- A tail cutoff for the original law controls every positive rescaling. -/
theorem scaled_quarter_tail (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {a T : ℝ} (ha : 0 < a) (hp : ν.real {y | a < |y|} ≤ 1 / 4) (ht : 0 < T) :
    (ν.map (fun y ↦ y / T)).real {y | 4 * (a / T) < |y|} ≤ 1 / 4 := by
  have hm : MeasurableSet {y : ℝ | 4 * (a / T) < |y|} :=
    measurableSet_lt measurable_const measurable_id.norm
  rw [measureReal_def, Measure.map_apply (by fun_prop) hm]
  refine le_trans (measureReal_mono ?_) hp
  intro y hy
  change 4 * (a / T) < |y / T| at hy
  rw [abs_div, abs_of_pos ht, ← mul_div_assoc, div_lt_div_iff_of_pos_right ht] at hy
  exact (by linarith : a < |y|)

end ELU
