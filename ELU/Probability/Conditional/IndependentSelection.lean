/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A selection rule with an independent comparison event

Factor the mean of a selected variable under independence. For a
possibly dependent selection rule, express the remaining error as a
signed difference of selections on the original probability space.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace ELU

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
  {μ : Measure Ω} {X : Ω → E} {Y : Ω → F}
  {f : E → ℝ} {s : Set F}

/-- Select a function of one observation using an event in an independent
observation. The event may have probability zero. -/
theorem integral_indep_selection (hi : IndepFun X Y μ) (hx : AEMeasurable X μ)
    (hy : Measurable Y) (hf : Measurable f) (hs : MeasurableSet s) :
    (∫ ω, (Y ⁻¹' s).indicator (fun w ↦ f (X w)) ω ∂μ) =
      (∫ ω, f (X ω) ∂μ) * μ.real (Y ⁻¹' s) := by
  classical
  have h := hi.integral_fun_comp_mul_comp (f := f) (g := s.indicator 1)
    hx hy.aemeasurable hf.aestronglyMeasurable
    (measurable_const.indicator hs).aestronglyMeasurable
  rw [← integral_indicator_one (hy hs)]
  simpa only [Set.indicator, Set.mem_preimage, Pi.one_apply, mul_ite, mul_one, mul_zero] using h

/-- Exact decomposition under a change of selection rule. Only the
comparison rule is required to be independent of the response. -/
theorem integral_selection_replacement (hi : IndepFun X Y μ) (hx : AEMeasurable X μ)
    (hy : Measurable Y) (hf : Measurable f) (hs : MeasurableSet s)
    (hint : Integrable (fun ω ↦ f (X ω)) μ) {t : Set Ω} (ht : MeasurableSet t) :
    (∫ ω, t.indicator (fun w ↦ f (X w)) ω ∂μ) =
      (∫ ω, f (X ω) ∂μ) * μ.real (Y ⁻¹' s) +
        ∫ ω, f (X ω) * (t.indicator 1 ω - (Y ⁻¹' s).indicator 1 ω) ∂μ := by
  classical
  have he (ω : Ω) :
      f (X ω) * (t.indicator 1 ω - (Y ⁻¹' s).indicator 1 ω) =
        t.indicator (fun w ↦ f (X w)) ω - (Y ⁻¹' s).indicator (fun w ↦ f (X w)) ω := by
    simp only [mul_sub, Set.indicator, Pi.one_apply, mul_ite, mul_one, mul_zero]
  simp_rw [he]
  rw [integral_sub (hint.indicator ht) (hint.indicator (hy hs)),
    integral_indep_selection hi hx hy hf hs, add_sub_cancel]

end ELU
