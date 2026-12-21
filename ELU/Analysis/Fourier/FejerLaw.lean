/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Fourier.FejerPrimitive
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Ring

/-!
# A smoothing probability with a triangular Fourier weight

The mass of the squared sinc kernel serves as its normalization.
No closed form for this positive constant is needed.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
namespace ELU

/-- Total mass before normalization. -/
noncomputable def fejerMass : ℝ := ∫ y, fejer y

theorem fejerMass_pos : 0 < fejerMass := integral_fejer_pos

/-- The law with normalized squared sinc density. -/
noncomputable def fejerLaw : Measure ℝ :=
  volume.withDensity fun y ↦ ENNReal.ofReal (fejer y / fejerMass)

/-- Evaluate the measure of a measurable set using the unnormalized kernel. -/
theorem fejerLaw_apply {s : Set ℝ} (hs : MeasurableSet s) :
    fejerLaw s = ENNReal.ofReal ((∫ x in s, fejer x) / fejerMass) := by
  unfold fejerLaw
  rw [withDensity_apply _ hs, ← integral_div,
    ofReal_integral_eq_lintegral_ofReal (integrable_fejer.integrableOn.div_const _)
      (Eventually.of_forall fun x ↦ div_nonneg (fejer_nonneg x) fejerMass_pos.le)]

theorem fejerLaw_probability : IsProbabilityMeasure fejerLaw where
  measure_univ := by
    rw [fejerLaw_apply MeasurableSet.univ, setIntegral_univ]
    exact (congrArg ENNReal.ofReal (div_self fejerMass_pos.ne')).trans ENNReal.ofReal_one

theorem fejerLaw_cdf (x : ℝ) :
    cdf fejerLaw x = (∫ y in Iic x, fejer y) / fejerMass := by
  have := fejerLaw_probability
  rw [cdf_eq_real, measureReal_def, fejerLaw_apply measurableSet_Iic, ENNReal.toReal_ofReal]
  exact div_nonneg (integral_nonneg fejer_nonneg) fejerMass_pos.le

/-- The increment formula is valid on both sides of zero. -/
theorem fejerLaw_cdf_add (x : ℝ) :
    cdf fejerLaw x = cdf fejerLaw 0 + fejerPrimitive x / fejerMass := by
  rw [fejerLaw_cdf, fejerLaw_cdf, ← integral_fejer_Iic_sub]
  ring

end ELU
