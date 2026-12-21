/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Conditional.ConditionalEventCovariance
public import ELU.Probability.Conditional.ConditionalDifference
public import ELU.Probability.Conditional.EventDifference
import Mathlib.Tactic.Ring

/-!
# Conditional covariance under coupled changes in selection
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace ELU

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E} {Y : Ω → F}
  {U V W Z : Ω → ℝ} {f g : E → ℝ} {p q r s : E → F → Prop}

/-- Freeze the first input, using a single draw of the second input
in all four selections. Each change keeps its original weight. -/
theorem conditional_selection_difference (hi : IndepFun X Y μ) (hx : Measurable X)
    (hy : Measurable Y) (hf : Measurable f) (hg : Measurable g)
    (hfi : MemLp (fun ω ↦ f (X ω)) 2 μ) (hgi : MemLp (fun ω ↦ g (X ω)) 2 μ)
    (hp : MeasurableSet {z : E × F | p z.1 z.2}) (hq : MeasurableSet {z : E × F | q z.1 z.2})
    (hr : MeasurableSet {z : E × F | r z.1 z.2}) (hs : MeasurableSet {z : E × F | s z.1 z.2})
    (hu : U =ᵐ[μ] fun ω ↦ f (X ω) * {w | p (X w) (Y w)}.indicator 1 ω)
    (hv : V =ᵐ[μ] fun ω ↦ f (X ω) * {w | q (X w) (Y w)}.indicator 1 ω)
    (hw : W =ᵐ[μ] fun ω ↦ g (X ω) * {w | r (X w) (Y w)}.indicator 1 ω)
    (hz : Z =ᵐ[μ] fun ω ↦ g (X ω) * {w | s (X w) (Y w)}.indicator 1 ω) :
    μ[(U - V) * (W - Z) | MeasurableSpace.comap X inferInstance] -
      μ[U - V | MeasurableSpace.comap X inferInstance] *
      μ[W - Z | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω ↦ (f (X ω) * g (X ω)) * eventDifferenceCov μ
        {w | p (X ω) (Y w)} {w | q (X ω) (Y w)}
        {w | r (X ω) (Y w)} {w | s (X ω) (Y w)} := by
  have hl {a : E → ℝ} {t : E → F → Prop} {B : Ω → ℝ}
      (ha : MemLp (fun ω ↦ a (X ω)) 2 μ)
      (ht : MeasurableSet {z : E × F | t z.1 z.2})
      (hb : B =ᵐ[μ] fun ω ↦ a (X ω) * {w | t (X w) (Y w)}.indicator 1 ω) :
      MemLp B 2 μ := by
    have ht' : MeasurableSet {w | t (X w) (Y w)} := (hx.prodMk hy) ht
    refine (memLp_congr_ae ?_).mpr (ha.indicator ht'.nullMeasurableSet)
    filter_upwards [hb] with ω hω
    by_cases h : t (X ω) (Y ω) <;> simp [hω,h]
  refine (conditional_covariance_difference _ (hl hfi hp hu) (hl hfi hq hv)
    (hl hgi hr hw) (hl hgi hs hz)).trans ?_
  have h1 := conditional_event_covariance hi hx hy hf hg hfi hgi hp hr hu hw
  have h2 := conditional_event_covariance hi hx hy hf hg hfi hgi hp hs hu hz
  have h3 := conditional_event_covariance hi hx hy hf hg hfi hgi hq hr hv hw
  have h4 := conditional_event_covariance hi hx hy hf hg hfi hgi hq hs hv hz
  filter_upwards [h1,h2,h3,h4] with ω h1' h2' h3' h4'
  simp only [Pi.sub_apply, Pi.mul_apply] at h1' h2' h3' h4' ⊢
  rw [h1', h2', h3', h4', eventDifferenceCov]
  ring

end ELU
