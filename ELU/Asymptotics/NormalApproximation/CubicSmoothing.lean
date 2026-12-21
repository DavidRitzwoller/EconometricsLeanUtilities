/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Fourier.FourierSmoothing
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A cubic characteristic function bound implies a CDF bound

Integrate the exponentially damped cubic estimate after canceling a
single power of frequency. The constant depends only on the damping
coefficient.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Set
namespace ELU

/-- A comparison up to frequency T with coefficient r gives error of
order r plus the reciprocal cutoff. -/
theorem gaussian_fourier_cubic {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      Integrable id μ → ∀ {T r : ℝ}, 0 < T → 0 ≤ r →
      (∀ t ∈ Ioc 0 T, ‖charFun μ t - charFun (gaussianReal 0 1) t‖ ≤
        r * t ^ 3 * exp (-b * t ^ 2)) →
      ∀ x : ℝ, |cdf μ x - cdf (gaussianReal 0 1) x| ≤ C * (r + 1 / T) := by
  let w := fun t : ℝ ↦ t ^ 2 * exp (-b * t ^ 2)
  have hw : Integrable w := by
    simpa only [rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
  have hn (t : ℝ) : 0 ≤ w t := by unfold w; positivity
  have hp : 0 ≤ ∫ t, w t := integral_nonneg hn
  have hf := fejerMass_pos
  obtain ⟨a, ha, hu⟩ := gaussian_fourier_smoothing
  let B := 2 * ((∫ t, w t) / fejerMass)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B + 16 * a, by positivity, ?_⟩
  intro μ _ hi T r ht hr he x
  have hc (t : ℝ) (h : t ∈ Ioc 0 T) :
      ‖charFun μ t - charFun (gaussianReal 0 1) t‖ ≤ t * (r * w t) := by
    exact (he t h).trans_eq (by unfold w; ring)
  refine (hu μ hi ht (hw.const_mul r) (fun t ↦ mul_nonneg hr (hn t)) hc x).trans ?_
  rw [integral_const_mul]
  calc
    _ = B * r + 16 * a * (1 / T) := by unfold B; ring
    _ ≤ _ := by
      linarith only [mul_nonneg hB (by positivity : 0 ≤ 1 / T), mul_nonneg ha.le hr]

end ELU
