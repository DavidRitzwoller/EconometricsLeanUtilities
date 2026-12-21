/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Atomlessness by conditioning on an independent variable

Sections may have different exceptional sets. Independence and measurability
of the joint event let us apply the product measure criterion.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A measurable event holding for almost all sections of independent laws
holds almost surely for the original pair. -/
theorem ae_of_indep_sections {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {X : Ω → E} {Y : Ω → F} (hx : AEMeasurable X μ) (hy : AEMeasurable Y μ)
    (hi : IndepFun X Y μ) (p : E × F → Prop) (hp : MeasurableSet {z | p z})
    (hs : ∀ᵐ x ∂μ.map X, ∀ᵐ y ∂μ.map Y, p (x, y)) : ∀ᵐ ω ∂μ, p (X ω, Y ω) := by
  apply ae_of_ae_map (hx.prodMk hy) (p := p)
  rw [hi.map_prod_eq_prod_map_map hx hy, Measure.ae_prod_iff_ae_ae hp]
  exact hs

omit [IsFiniteMeasure μ] in
/-- Evaluation of an atomless marginal at any prescribed point gives zero mass. -/
theorem ae_map_ne_of_ae_ne {X : Ω → ℝ} (hm : AEMeasurable X μ)
    (h : ∀ a, ∀ᵐ ω ∂μ, X ω ≠ a) (a : ℝ) : ∀ᵐ x ∂μ.map X, x ≠ a :=
  (ae_map_iff hm (measurableSet_singleton a).compl).mpr (h a)

/-- Adding an independent real variable preserves atomlessness. -/
theorem ae_add_ne_of_indep {X Y : Ω → ℝ} (hx : AEMeasurable X μ) (hy : AEMeasurable Y μ)
    (hi : IndepFun X Y μ) (h : ∀ a, ∀ᵐ ω ∂μ, Y ω ≠ a) (a : ℝ) :
    ∀ᵐ ω ∂μ, X ω + Y ω ≠ a := by
  refine ae_of_indep_sections hx hy hi (fun z ↦ z.1 + z.2 ≠ a)
    (measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const).compl ?_
  exact ae_of_all _ fun x ↦ (ae_map_ne_of_ae_ne hy h (a - x)).mono
    fun y he hyx ↦ he (eq_sub_iff_add_eq.mpr ((add_comm y x).trans hyx))

/-- One atomless summand suffices in an independent finite sum. -/
theorem ae_sum_ne_of_indep {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ}
    (hm : ∀ i, AEMeasurable (X i) μ) (hi : iIndepFun X μ) (i : ι)
    (h : ∀ a, ∀ᵐ ω ∂μ, X i ω ≠ a) (a : ℝ) : ∀ᵐ ω ∂μ, ∑ j, X j ω ≠ a := by
  classical
  have hi' := hi.indepFun_finsetSum_of_notMem₀ hm (notMem_erase i univ)
  have hs := ae_add_ne_of_indep (by fun_prop) (hm i) hi' h a
  filter_upwards [hs] with ω hω
  rw [← Finset.sum_erase_add _ _ (mem_univ i)]
  simpa only [Finset.sum_apply] using hω

end ELU
