/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Finite probability mixtures

No measurable space on the label type is needed until we write
the expectation as an integral under the label distribution.
-/

@[expose] public section
open MeasureTheory Finset
open scoped ENNReal BigOperators
namespace ELU

variable {E Ω : Type*} [Fintype E] [MeasurableSpace Ω]

noncomputable def uniformLabels (E : Type*) [Fintype E] [Nonempty E] : PMF E :=
  PMF.ofFintype (fun _ ↦ (Fintype.card E : ℝ≥0∞)⁻¹) (by
    rw [sum_const, card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel]
    · exact_mod_cast Fintype.card_pos.ne'
    · exact ENNReal.natCast_ne_top _)

theorem uniformLabels_real [Nonempty E] (e : E) :
    (uniformLabels E e).toReal = (Fintype.card E : ℝ)⁻¹ := by
  change ((Fintype.card E : ℝ≥0∞)⁻¹).toReal = _
  simp

theorem integral_uniformLabels [Nonempty E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (f : E → ℝ) : (∫ e, f e ∂(uniformLabels E).toMeasure) = 𝔼 e, f e := by
  rw [PMF.integral_eq_sum, Fintype.expect_eq_sum_div_card]
  simp only [smul_eq_mul, uniformLabels_real, ← Finset.mul_sum, div_eq_mul_inv]
  exact mul_comm _ _

noncomputable def finiteMixture (p : PMF E) (Q : E → Measure Ω) : Measure Ω :=
  ∑ e, p e • Q e

theorem finiteMixture_probability (p : PMF E) {Q : E → Measure Ω}
    (hp : ∀ e, IsProbabilityMeasure (Q e)) : IsProbabilityMeasure (finiteMixture p Q) := by
  constructor
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  simpa [finiteMixture, _root_.sum_apply] using h

theorem integrable_finiteMixture (p : PMF E) {Q : E → Measure Ω}
    {f : Ω → ℝ} (hf : ∀ e, Integrable f (Q e)) : Integrable f (finiteMixture p Q) :=
  integrable_finsetSum_measure.mpr fun e _ ↦ (hf e).smul_measure (p.apply_ne_top _)

theorem integral_finiteMixture_sum (p : PMF E) {Q : E → Measure Ω}
    {f : Ω → ℝ} (hf : ∀ e, Integrable f (Q e)) :
    (∫ y, f y ∂finiteMixture p Q) = ∑ e, (p e).toReal * ∫ y, f y ∂Q e := by
  rw [finiteMixture, integral_finsetSum_measure (fun e _ ↦ (hf e).smul_measure (p.apply_ne_top _))]
  simp only [integral_smul_measure, smul_eq_mul]

theorem integral_finiteMixture [MeasurableSpace E] [MeasurableSingletonClass E]
    (p : PMF E) {Q : E → Measure Ω} {f : Ω → ℝ} (hf : ∀ e, Integrable f (Q e)) :
    (∫ y, f y ∂finiteMixture p Q) = ∫ e, ∫ y, f y ∂Q e ∂p.toMeasure := by
  rw [integral_finiteMixture_sum p hf, PMF.integral_eq_sum]
  simp only [smul_eq_mul]

theorem integral_uniformMixture [Nonempty E] {Q : E → Measure Ω}
    {f : Ω → ℝ} (hf : ∀ e, Integrable f (Q e)) :
    (∫ y, f y ∂finiteMixture (uniformLabels E) Q) = 𝔼 e, ∫ y, f y ∂Q e := by
  rw [integral_finiteMixture_sum _ hf, Fintype.expect_eq_sum_div_card]
  simp only [uniformLabels_real, ← Finset.mul_sum, div_eq_mul_inv]
  exact mul_comm _ _

variable {S : Type*} [Fintype S] [Nonempty E]

/-- Independently draw a uniform label and a finite weight. -/
noncomputable def layerMixture (p : PMF S) (Q : E → S → Measure Ω) : Measure Ω :=
  finiteMixture (uniformLabels E) fun e ↦ finiteMixture p (Q e)

theorem layerMixture_probability (p : PMF S) {Q : E → S → Measure Ω}
    (hp : ∀ e i, IsProbabilityMeasure (Q e i)) : IsProbabilityMeasure (layerMixture p Q) :=
  finiteMixture_probability _ fun e ↦ finiteMixture_probability _ (hp e)

variable [MeasurableSpace S] [MeasurableSingletonClass S]

theorem layerMixture_integral (p : PMF S) {Q : E → S → Measure Ω} {f : Ω → ℝ}
    (hf : ∀ e i, Integrable f (Q e i)) :
    (∫ y, f y ∂layerMixture p Q) = 𝔼 e, ∫ i, ∫ y, f y ∂Q e i ∂p.toMeasure := by
  rw [layerMixture, integral_uniformMixture (fun e ↦ integrable_finiteMixture _ (hf e))]
  exact expect_congr rfl fun e _ ↦ integral_finiteMixture p (hf e)

theorem layerMixture_real (p : PMF S) {Q : E → S → Measure Ω}
    (hp : ∀ e i, IsProbabilityMeasure (Q e i)) {A : Set Ω} (ha : MeasurableSet A) :
    (layerMixture p Q).real A = 𝔼 e, ∫ i, (Q e i).real A ∂p.toMeasure := by
  have hi (e : E) (i : S) : Integrable (A.indicator (1 : Ω → ℝ)) (Q e i) :=
    (integrable_const (1 : ℝ)).indicator ha
  simpa only [integral_indicator_one ha] using layerMixture_integral p hi

end ELU
