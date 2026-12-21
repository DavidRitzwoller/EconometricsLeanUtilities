/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Asymptotics.NormalApproximation.GaussianEnvelope
public import ELU.Analysis.Fourier.CharacteristicTaylor
public import ELU.Probability.Moments.ThirdMoment
import Mathlib.Tactic.Ring

/-!
# Gaussian comparison for a single characteristic function

Use the quadratic Taylor polynomial and the moment comparison to
control both factors and their difference at every nonnegative frequency.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace ELU

/-- Common factor bound together with the scaled cubic error. -/
theorem charFun_gaussian_envelope {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (h : MemLp X 3 μ) (hm : (∫ ω, X ω ∂μ) = 0) {t : ℝ} (ht : 0 ≤ t) :
    let q := -(∫ ω, X ω ^ 2 ∂μ) * t ^ 2 / 2
    let p := (∫ ω, |X ω| ^ 3 ∂μ) * t ^ 3
    ‖charFun (μ.map X) t‖ ≤ exp (q + p) ∧
      ‖(exp q : ℂ)‖ ≤ exp (q + p) ∧
      ‖charFun (μ.map X) t - (exp q : ℂ)‖ ≤ exp (q + p) * (4 * p) := by
  let v := ∫ ω, X ω ^ 2 ∂μ
  have hv : 0 ≤ v := integral_nonneg fun _ ↦ sq_nonneg _
  have he : (√v * t) ^ 2 = v * t ^ 2 := by rw [mul_pow, sq_sqrt hv]
  have hr : (√v * t) ^ 3 ≤ (∫ ω, |X ω| ^ 3 ∂μ) * t ^ 3 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sqrt_second_cube_le_third h) (by positivity)
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff h.aestronglyMeasurable.aemeasurable).mpr inferInstance
  have hx := quadratic_gaussian_envelope (by positivity) hr
    (norm_charFun_le_one (μ := μ.map X) t) (by
      rw [he]
      push_cast
      exact charFun_quadratic_error h hm ht)
  simpa only [he, neg_mul, neg_div, v] using hx

end ELU
