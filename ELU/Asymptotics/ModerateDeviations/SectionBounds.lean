/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Removing conditioning on an independent input

Use the product law of two independent inputs to compute the probability
of a joint event. Bounds for sections on a measurable good set then
give unconditional probability bounds.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace ELU

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E} {Y : Ω → F}

/-- Fubini for the probability of a measurable event of independent inputs.
The section probability can be evaluated on the original space. -/
theorem indep_section_integral (hx : AEMeasurable X μ) (hy : AEMeasurable Y μ)
    (hi : IndepFun X Y μ) (p : E × F → Prop) (hp : MeasurableSet {z | p z}) :
    Integrable (fun x ↦ μ.real {ω | p (x, Y ω)}) (μ.map X) ∧
    μ.real {ω | p (X ω, Y ω)} = ∫ x, μ.real {ω | p (x, Y ω)} ∂μ.map X := by
  let f := {z | p z}.indicator (1 : E × F → ℝ)
  have hf : Integrable f ((μ.map X).prod (μ.map Y)) :=
    (integrable_const (1 : ℝ)).indicator hp
  have he : (fun x ↦ μ.real {ω | p (x, Y ω)}) =
      fun x ↦ ∫ y, f (x, y) ∂μ.map Y := by
    funext x
    have hpx : MeasurableSet {y | p (x, y)} :=
      hp.preimage (measurable_const.prodMk measurable_id)
    have ht : (μ.map Y).real {y | p (x, y)} = μ.real {ω | p (x, Y ω)} := by
      rw [measureReal_def, Measure.map_apply_of_aemeasurable hy hpx]
      rfl
    rw [← ht, ← integral_indicator_one hpx]
    rfl
  rw [he]
  refine ⟨hf.integral_prod_left, ?_⟩
  rw [← integral_prod f hf, ← hi.map_prod_eq_prod_map_map hx hy]
  unfold f
  rw [integral_indicator_one hp, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable (hx.prodMk hy) hp]
  rfl

/-- Bounds on a set of good inputs imply an unconditional lower bound
weighted by its probability and an upper bound with the exceptional
probability added. -/
theorem integral_on_good_bounds {ν : Measure E} [IsProbabilityMeasure ν]
    {G : Set E} (hG : MeasurableSet G) {f : E → ℝ} (hf : Integrable f ν)
    (hf' : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {a b : ℝ} (hb : 0 ≤ b) (h : ∀ x ∈ G, a ≤ f x ∧ f x ≤ b) :
    a * ν.real G ≤ ∫ x, f x ∂ν ∧ (∫ x, f x ∂ν) ≤ b + ν.real Gᶜ := by
  constructor
  · have ht : ∫ x, G.indicator (fun _ ↦ a) x ∂ν ≤ ∫ x, f x ∂ν := by
      refine integral_mono ((integrable_const a).indicator hG) hf fun x ↦ ?_
      by_cases hx : x ∈ G
      · simpa only [Set.indicator_of_mem hx] using (h x hx).1
      · simpa only [Set.indicator_of_notMem hx] using (hf' x).1
    rwa [integral_indicator_const a hG, smul_eq_mul, mul_comm] at ht
  · have ht : (∫ x, f x ∂ν) ≤ ∫ x, b + Gᶜ.indicator (1 : E → ℝ) x ∂ν := by
      refine integral_mono hf ((integrable_const b).add
        ((integrable_const (1 : ℝ)).indicator hG.compl)) fun x ↦ ?_
      change f x ≤ b + Gᶜ.indicator (1 : E → ℝ) x
      by_cases hx : x ∈ G
      · simpa [hx] using (h x hx).2
      · rw [Set.indicator_of_mem (Set.mem_compl hx), Pi.one_apply]
        exact (hf' x).2.trans (le_add_of_nonneg_left hb)
    have hi : Integrable (Gᶜ.indicator (1 : E → ℝ)) ν :=
      (integrable_const (1 : ℝ)).indicator hG.compl
    rwa [integral_add (integrable_const b) hi,
      integral_const, probReal_univ, one_smul, integral_indicator_one hG.compl] at ht

/-- The lower and upper section bounds for independent inputs. -/
theorem indep_section_bounds (hx : AEMeasurable X μ) (hy : AEMeasurable Y μ)
    (hi : IndepFun X Y μ) (p : E × F → Prop) (hp : MeasurableSet {z | p z})
    {G : Set E} (hG : MeasurableSet G) {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x ∈ G, a ≤ μ.real {ω | p (x, Y ω)} ∧ μ.real {ω | p (x, Y ω)} ≤ b) :
    a * (μ.map X).real G ≤ μ.real {ω | p (X ω, Y ω)} ∧
      μ.real {ω | p (X ω, Y ω)} ≤ b + (μ.map X).real Gᶜ := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hx).mpr inferInstance
  obtain ⟨hf, he⟩ := indep_section_integral hx hy hi p hp
  rw [he]
  exact integral_on_good_bounds hG hf (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩) hb h

end ELU
