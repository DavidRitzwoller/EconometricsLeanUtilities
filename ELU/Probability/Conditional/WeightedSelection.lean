/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.ConditionalMeanLaw
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditioning weighted indicators on an independent input

The selection event may depend on both arguments. The weight only
depends on the argument that is kept fixed in the section probability.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace ELU

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E} {Y : Ω → F}
  {f : E → ℝ} {p q : E → F → Prop}

/-- Integrate the independent argument out of a weighted event. -/
theorem condExp_weighted_indicator (hi : IndepFun X Y μ) (hx : Measurable X)
    (hy : Measurable Y) (hf : Measurable f) (hint : Integrable (fun ω ↦ f (X ω)) μ)
    (hp : MeasurableSet {z : E × F | p z.1 z.2}) :
    μ[fun ω ↦ f (X ω) * {w | p (X w) (Y w)}.indicator 1 ω |
        MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω ↦ f (X ω) * μ.real {w | p (X ω) (Y w)} := by
  let A := {z : E × F | p z.1 z.2}
  let g (z : E × F) := f z.1 * A.indicator 1 z
  have hg : Measurable g := (hf.comp measurable_fst).mul (measurable_const.indicator hp)
  have ht : Integrable (fun ω ↦ g (X ω, Y ω)) μ := by
    have ha := hint.indicator (hp.preimage (hx.prodMk hy))
    refine ha.congr (.of_forall fun ω ↦ ?_)
    simp only [g, A, Set.indicator, Pi.one_apply, mul_ite, mul_one, mul_zero]
    rfl
  refine (condExp_independent_input hx hy hi hg ht).trans ?_
  filter_upwards with ω
  have hs : MeasurableSet {y | p (X ω) y} :=
    hp.preimage (measurable_const.prodMk measurable_id)
  have he : (μ.map Y).real {y | p (X ω) y} = μ.real {w | p (X ω) (Y w)} := by
    rw [measureReal_def, Measure.map_apply hy hs]
    rfl
  rw [← he, ← integral_indicator_one hs, ← integral_const_mul]
  rfl

/-- A signed change of selection equals the corresponding difference
of section probabilities integrated against the original weight. -/
theorem integral_weighted_selection_change (hi : IndepFun X Y μ) (hx : Measurable X)
    (hy : Measurable Y) (hf : Measurable f) (hint : Integrable (fun ω ↦ f (X ω)) μ)
    (hp : MeasurableSet {z : E × F | p z.1 z.2}) (hq : MeasurableSet {z : E × F | q z.1 z.2}) :
    (∫ ω, f (X ω) * ({w | p (X w) (Y w)}.indicator 1 ω -
      {w | q (X w) (Y w)}.indicator 1 ω) ∂μ) =
      ∫ ω, f (X ω) * (μ.real {w | p (X ω) (Y w)} - μ.real {w | q (X ω) (Y w)}) ∂μ := by
  have hs (r : E → F → Prop) (hr : MeasurableSet {z : E × F | r z.1 z.2}) :
      Integrable (fun ω ↦ f (X ω) * {w | r (X w) (Y w)}.indicator 1 ω) μ := by
    refine (hint.indicator (hr.preimage (hx.prodMk hy))).congr (.of_forall fun ω ↦ ?_)
    simp only [Set.indicator, Pi.one_apply, mul_ite,
      mul_one, mul_zero]
    rfl
  have he := (condExp_weighted_indicator hi hx hy hf hint hp).sub
    (condExp_weighted_indicator hi hx hy hf hint hq)
  simp_rw [mul_sub]
  rw [integral_sub (hs p hp) (hs q hq), ← integral_condExp hx.comap_le (f := fun ω ↦
    f (X ω) * {w | p (X w) (Y w)}.indicator 1 ω), ← integral_condExp hx.comap_le (f := fun ω ↦
    f (X ω) * {w | q (X w) (Y w)}.indicator 1 ω),
    ← integral_sub integrable_condExp integrable_condExp]
  exact integral_congr_ae he

end ELU
