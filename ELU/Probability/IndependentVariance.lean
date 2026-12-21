/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.ConditionalVariance
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Moments.Variance

/-!
# Conditional variance of an independent treatment

Independence makes the conditional treatment variance constant. This permits
cancelling its positive value from a weighted between/within comparison.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ELU

/-- An independent real variable has constant conditional variance. The identity
uses mathlib's total definitions; square integrability supplies its usual
finite-variance meaning. -/
theorem condVar_eq_variance_of_indep {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → ℝ) (U : Ω → S)
    (hW : Measurable W) (hU : Measurable U) (hI : IndepFun W U μ) :
    condVar (MeasurableSpace.comap U inferInstance) W μ =ᵐ[μ]
      fun _ ↦ variance W μ := by
  have hmW : Measurable[MeasurableSpace.comap W inferInstance] W :=
    measurable_iff_comap_le.mpr le_rfl
  have hc := condExp_indep_eq hW.comap_le hU.comap_le hmW.stronglyMeasurable hI
  have hs : StronglyMeasurable[MeasurableSpace.comap W inferInstance]
      (fun ω ↦ (W ω - ∫ ω, W ω ∂μ) ^ 2) :=
    ((hmW.sub_const _).pow_const 2).stronglyMeasurable
  have hv := condExp_indep_eq hW.comap_le hU.comap_le hs hI
  have he : (fun ω ↦ (W ω - μ[W | MeasurableSpace.comap U inferInstance] ω) ^ 2) =ᵐ[μ]
      (fun ω ↦ (W ω - ∫ ω, W ω ∂μ) ^ 2) := by
    filter_upwards [hc] with ω hω
    rw [hω]
  exact (condExp_congr_ae he).trans (hv.trans (Filter.Eventually.of_forall
    (fun _ ↦ (variance_eq_integral hW.aemeasurable).symm)))

/-- The treatment-variance-weighted comparison reduces to the unweighted one
under independence and strictly positive treatment variance. -/
theorem between_comparison_of_indep {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → ℝ) (U : Ω → S)
    (hW : Measurable W) (hU : Measurable U) (hI : IndepFun W U μ)
    (A B : Ω → ℝ) (K : ℝ) (hV : 0 < variance W μ)
    (hBound : (∫ ω, condVar (MeasurableSpace.comap U inferInstance) W μ ω * A ω ∂μ) ≤
      K * ∫ ω, condVar (MeasurableSpace.comap U inferInstance) W μ ω * B ω ∂μ) :
    (∫ ω, A ω ∂μ) ≤ K * ∫ ω, B ω ∂μ := by
  have hv := condVar_eq_variance_of_indep μ W U hW hU hI
  have he (X : Ω → ℝ) :
      (∫ ω, condVar (MeasurableSpace.comap U inferInstance) W μ ω * X ω ∂μ) =
        variance W μ * ∫ ω, X ω ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hv] with ω hω
    rw [hω]
  rw [he A, he B, mul_left_comm K] at hBound
  exact (mul_le_mul_iff_of_pos_left hV).mp hBound

end ELU
