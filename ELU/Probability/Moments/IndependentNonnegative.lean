/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonnegative losses evaluated at two independent arguments
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace ELU

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E} {Y : Ω → F} {K : ℝ}

/-- A uniform bound on the expectations of almost all sections gives both
integrability and the same bound for the joint loss. -/
theorem indep_nonneg_integral_le (hx : AEMeasurable X μ) (hy : AEMeasurable Y μ)
    (hi : IndepFun X Y μ) {f : E × F → ℝ} (hf : Measurable f) (hn : ∀ z, 0 ≤ f z)
    (h : ∀ᵐ x ∂μ.map X, Integrable (fun ω ↦ f (x, Y ω)) μ ∧
      (∫ ω, f (x, Y ω) ∂μ) ≤ K) :
    Integrable (fun ω ↦ f (X ω, Y ω)) μ ∧ (∫ ω, f (X ω, Y ω) ∂μ) ≤ K := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hx).mpr inferInstance
  have hs (x : E) : Measurable (fun y ↦ f (x, y)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have he : ∀ᵐ x ∂μ.map X, Integrable (fun y ↦ f (x, y)) (μ.map Y) ∧
      (∫ y, f (x, y) ∂μ.map Y) ≤ K := by
    filter_upwards [h] with x h
    rw [integrable_map_measure (hs x).aestronglyMeasurable hy,
      integral_map hy (hs x).aestronglyMeasurable]
    exact h
  have hb : Integrable (fun x ↦ ∫ y, f (x, y) ∂μ.map Y) (μ.map X) := by
    refine (integrable_const K).mono'
      hf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [he] with x h
    rw [Real.norm_of_nonneg (integral_nonneg (fun y ↦ hn (x, y)))]
    exact h.2
  have hp : Integrable f ((μ.map X).prod (μ.map Y)) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine ⟨he.mono fun _ h ↦ h.1, ?_⟩
    simpa only [fun z ↦ Real.norm_of_nonneg (hn z)] using hb
  constructor
  · rw [← hi.map_prod_eq_prod_map_map hx hy,
      integrable_map_measure hf.aestronglyMeasurable (hx.prodMk hy)] at hp
    exact hp
  · have hl := integral_mono_ae hb (integrable_const K) (he.mono fun _ h ↦ h.2)
    rw [← integral_prod f hp, ← hi.map_prod_eq_prod_map_map hx hy,
      integral_map (hx.prodMk hy) hf.aestronglyMeasurable] at hl
    exact hl.trans_eq (by simp)

end ELU
