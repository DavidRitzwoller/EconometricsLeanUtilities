/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Conditional.IndependentSelection
public import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.Linarith

/-!
# Joint probabilities and the covariance of two selections
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace ELU

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
  {μ : Measure Ω} {X : Ω → E} {Y : Ω → F} {s t : Set Ω}

/-- Covariance of the two event indicators, in probabilities. -/
noncomputable def eventCov (μ : Measure Ω) (s t : Set Ω) : ℝ :=
  μ.real (s ∩ t) - μ.real s * μ.real t

theorem eventCov_of_indep (hi : IndepFun X Y μ)
    {A : Set E} {B : Set F} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    eventCov μ (X ⁻¹' A) (Y ⁻¹' B) = 0 := by
  rw [eventCov, measureReal_def, hi.measure_inter_preimage_eq_mul A B ha hb,
    ENNReal.toReal_mul]
  exact sub_self _

omit [MeasurableSpace Ω] in
theorem selection_mul (s t : Set Ω) (f g : Ω → ℝ) :
    s.indicator f * t.indicator g = (s ∩ t).indicator (fun ω ↦ f ω * g ω) := by
  classical
  funext ω
  by_cases hs : ω ∈ s <;> by_cases ht : ω ∈ t <;> simp [hs, ht]

variable [IsProbabilityMeasure μ]

theorem eventCov_eq_indicator (hs : MeasurableSet s) (ht : MeasurableSet t) :
    eventCov μ s t = cov[s.indicator (fun _ ↦ (1 : ℝ)), t.indicator (fun _ ↦ (1 : ℝ)); μ] := by
  rw [covariance_eq_sub ((memLp_const _).indicator hs.nullMeasurableSet)
    ((memLp_const _).indicator ht.nullMeasurableSet), selection_mul, one_mul,
    eventCov, ← integral_indicator_one (hs.inter ht), ← integral_indicator_one hs,
    ← integral_indicator_one ht]
  rfl

theorem abs_eventCov_le_left (μ : Measure Ω) [IsProbabilityMeasure μ] (s t : Set Ω) :
    |eventCov μ s t| ≤ μ.real s := by
  have hm := measureReal_mono (μ := μ) (Set.inter_subset_left (s := s) (t := t))
  have h := mul_le_of_le_one_right (measureReal_nonneg (μ := μ) (s := s))
    (measureReal_le_one (μ := μ) (s := t))
  unfold eventCov
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans hm,
    (sub_le_self _ measureReal_nonneg).trans h⟩

/-- Factor the joint selected product and both marginal means. -/
theorem cov_indep_selection (hi : IndepFun X Y μ) (hx : AEMeasurable X μ)
    (hy : Measurable Y) {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf' : MemLp (fun ω ↦ f (X ω)) 2 μ) (hg' : MemLp (fun ω ↦ g (X ω)) 2 μ)
    {A B : Set F} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    cov[(Y ⁻¹' A).indicator (fun ω ↦ f (X ω)), (Y ⁻¹' B).indicator (fun ω ↦ g (X ω)); μ] =
      (∫ ω, f (X ω) * g (X ω) ∂μ) * μ.real ((Y ⁻¹' A) ∩ (Y ⁻¹' B)) -
      ((∫ ω, f (X ω) ∂μ) * μ.real (Y ⁻¹' A)) * ((∫ ω, g (X ω) ∂μ) * μ.real (Y ⁻¹' B)) := by
  rw [covariance_eq_sub (hf'.indicator (hy ha).nullMeasurableSet)
    (hg'.indicator (hy hb).nullMeasurableSet), selection_mul, ← Set.preimage_inter,
    integral_indep_selection hi hx hy (f := fun x ↦ f x * g x) (hf.mul hg) (ha.inter hb),
    integral_indep_selection hi hx hy hf ha, integral_indep_selection hi hx hy hg hb]

open Set in
theorem eventCov_compl_compl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    eventCov μ sᶜ tᶜ = eventCov μ s t := by
  rw [eventCov, eventCov, ← compl_union, measureReal_compl (hs.union ht),
    measureReal_compl hs, measureReal_compl ht, probReal_univ]
  linarith only [measureReal_union_add_inter (μ := μ) (s := s) ht]

end ELU
