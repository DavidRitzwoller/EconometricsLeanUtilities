/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.GCongr

/-!
# Relative root mean square risk over all measurable estimators

The loss takes values in the extended nonnegative reals, so an
estimator with infinite second moment is included without truncation.
-/

@[expose] public section
open MeasureTheory Real
open scoped ENNReal
namespace ELU

variable {Ω Θ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {T : Ω → ℝ} {a Δ p : ℝ}

/-- Relative root mean square error for a positive target. -/
noncomputable def relativeRMSE (μ : Measure Ω) (T : Ω → ℝ) (a : ℝ) : ℝ≥0∞ :=
  (∫⁻ y, ENNReal.ofReal ((T y - a) ^ 2) ∂μ) ^ (1 / 2 : ℝ) / ENNReal.ofReal a

/-- The estimator is chosen before the parameter. -/
noncomputable def minimaxRMSE (P : Θ → Measure Ω) (F : Θ → ℝ) : ℝ≥0∞ :=
  ⨅ T : {t : Ω → ℝ // Measurable t}, ⨆ θ, relativeRMSE (P θ) T.val (F θ)

theorem relativeRMSE_eq (ha : 0 < a) (ht : Integrable (fun y ↦ (T y - a) ^ 2) μ) :
    relativeRMSE μ T a = ENNReal.ofReal (√(∫ y, (T y - a) ^ 2 ∂μ) / a) := by
  have hi : 0 ≤ ∫ y, (T y - a) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [relativeRMSE, ENNReal.ofReal_div_of_pos ha, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg hi (by norm_num),
    ofReal_integral_eq_lintegral_ofReal ht (.of_forall fun _ ↦ sq_nonneg _)]

theorem relativeRMSE_lower [IsProbabilityMeasure μ] (ha : 0 < a) (hd : 0 ≤ Δ)
    (hp : 0 ≤ p) (hm : Measurable T) (ht : p ≤ μ.real {y | Δ ≤ |T y - a|}) :
    ENNReal.ofReal (Δ * √p / a) ≤ relativeRMSE μ T a := by
  have hx : Measurable (fun y ↦ ENNReal.ofReal ((T y - a) ^ 2)) :=
    ((hm.sub measurable_const).pow_const _).ennreal_ofReal
  have he : ENNReal.ofReal p ≤ μ {y | ENNReal.ofReal (Δ ^ 2) ≤ ENNReal.ofReal ((T y - a) ^ 2)} := by
    refine (ENNReal.ofReal_le_ofReal ht).trans ?_
    rw [ofReal_measureReal]
    apply measure_mono
    intro y hy
    change Δ ≤ |T y - a| at hy
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hd hy 2).trans_eq (sq_abs _))
  have hs : ENNReal.ofReal (Δ ^ 2 * p) ≤ ∫⁻ y, ENNReal.ofReal ((T y - a) ^ 2) ∂μ := by
    rw [ENNReal.ofReal_mul (sq_nonneg Δ)]
    exact (mul_le_mul_right he _).trans (mul_meas_ge_le_lintegral hx _)
  rw [relativeRMSE, ENNReal.ofReal_div_of_pos ha, ← Real.sqrt_sq hd,
    ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (sq_nonneg _) hp) (by norm_num)]
  exact ENNReal.div_le_div_right (ENNReal.rpow_le_rpow hs (by norm_num)) _

theorem minimaxRMSE_mono {I : Type*} (P : Θ → Measure Ω) (F : Θ → ℝ) (f : I → Θ) :
    minimaxRMSE (P ∘ f) (F ∘ f) ≤ minimaxRMSE P F := by
  refine iInf_mono fun T ↦ iSup_le fun i ↦ ?_
  exact le_iSup (fun θ ↦ relativeRMSE (P θ) T.val (F θ)) (f i)

end ELU
