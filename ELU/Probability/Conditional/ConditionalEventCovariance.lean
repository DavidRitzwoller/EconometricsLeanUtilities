/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Conditional.EventCovariance
public import ELU.Probability.Conditional.WeightedSelection
import Mathlib.Tactic.Ring

/-!
# Conditional covariance of two weighted selections

Both selections depend on the same pair of independent inputs.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace ELU

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E} {Y : Ω → F}
  {U V : Ω → ℝ} {f g : E → ℝ} {p q : E → F → Prop}

/-- Keep the common first argument fixed when computing both section
events and their intersection. -/
theorem conditional_event_covariance (hi : IndepFun X Y μ) (hx : Measurable X)
    (hy : Measurable Y) (hf : Measurable f) (hg : Measurable g)
    (hfi : MemLp (fun ω ↦ f (X ω)) 2 μ) (hgi : MemLp (fun ω ↦ g (X ω)) 2 μ)
    (hp : MeasurableSet {z : E × F | p z.1 z.2}) (hq : MeasurableSet {z : E × F | q z.1 z.2})
    (hu : U =ᵐ[μ] fun ω ↦ f (X ω) * {w | p (X w) (Y w)}.indicator 1 ω)
    (hv : V =ᵐ[μ] fun ω ↦ g (X ω) * {w | q (X w) (Y w)}.indicator 1 ω) :
    μ[U * V | MeasurableSpace.comap X inferInstance] -
      μ[U | MeasurableSpace.comap X inferInstance] *
      μ[V | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω ↦ (f (X ω) * g (X ω)) *
        eventCov μ {w | p (X ω) (Y w)} {w | q (X ω) (Y w)} := by
  have he : U * V =ᵐ[μ] fun ω ↦ (f (X ω) * g (X ω)) *
      {w | p (X w) (Y w) ∧ q (X w) (Y w)}.indicator 1 ω := by
    filter_upwards [hu,hv] with ω h1 h2
    by_cases h : p (X ω) (Y ω) <;> by_cases h' : q (X ω) (Y ω) <;>
      simp [h1, h2, h, h']
  have h1 := (condExp_congr_ae hu).trans
    (condExp_weighted_indicator hi hx hy hf (hfi.integrable one_le_two) hp)
  have h2 := (condExp_congr_ae hv).trans
    (condExp_weighted_indicator hi hx hy hg (hgi.integrable one_le_two) hq)
  have h3 := (condExp_congr_ae he).trans
    (condExp_weighted_indicator (p := fun x y ↦ p x y ∧ q x y) hi hx hy
      (hf.mul hg) (hfi.integrable_mul hgi) (hp.inter hq))
  filter_upwards [h1,h2,h3] with ω hω hω' hω''
  simp only [Pi.sub_apply, Pi.mul_apply, hω, hω', hω'', eventCov, Set.ofPred_and]
  ring

end ELU
