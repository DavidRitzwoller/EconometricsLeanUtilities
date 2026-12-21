/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A conditional mean shared across realizations of a law

Factor the conditional expectation on the state space once. Pull back the
integral characterization to each observation with the prescribed law.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace ELU

variable {Ω E B : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace B]

/-- A single measurable version works for every realization of the state law.
The almost-everywhere qualification is separate for each realization. -/
theorem exists_common_condExp (ν : Measure E) [IsProbabilityMeasure ν]
    {T : E → B} (hT : Measurable T) {f : E → ℝ} (hf : Measurable f)
    (hi : Integrable f ν) :
    ∃ g : B → ℝ, Measurable g ∧
      ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (V : Ω → E), Measurable V → μ.map V = ν →
        (fun ω ↦ g (T (V ω))) =ᵐ[μ]
          μ[fun ω ↦ f (V ω) | MeasurableSpace.comap (fun ω ↦ T (V ω)) inferInstance] := by
  obtain ⟨g, hg, he⟩ := (stronglyMeasurable_condExp :
    StronglyMeasurable[MeasurableSpace.comap T inferInstance]
      (ν[f | MeasurableSpace.comap T inferInstance])).exists_eq_measurable_comp
  refine ⟨g, hg.measurable, ?_⟩
  intro μ _ V hV hl
  have hm := hg.measurable.comp hT
  have hif : Integrable (f ∘ V) μ :=
    (integrable_map_measure hf.aestronglyMeasurable hV.aemeasurable).mp (hl.symm ▸ hi)
  have hig : Integrable ((g ∘ T) ∘ V) μ := by
    apply (integrable_map_measure hm.aestronglyMeasurable hV.aemeasurable).mp
    rw [hl, ← he]
    exact integrable_condExp
  refine ae_eq_condExp_of_forall_setIntegral_eq (hT.comp hV).comap_le hif
    (fun _ _ _ ↦ hig.integrableOn) ?_ ?_
  · intro s hs _
    obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    have ha : MeasurableSet[MeasurableSpace.comap T inferInstance] (T ⁻¹' A) := ⟨A, hA, rfl⟩
    have eq := setIntegral_condExp hT.comap_le hi ha
    rw [he] at eq
    exact (setIntegral_map (μ := μ) (hT hA) hm.aestronglyMeasurable hV.aemeasurable).symm.trans
      ((show (∫ z in T ⁻¹' A, (g ∘ T) z ∂μ.map V) = ∫ z in T ⁻¹' A, f z ∂μ.map V by
        rw [hl]; exact eq).trans
          (setIntegral_map (hT hA) hf.aestronglyMeasurable hV.aemeasurable))
  · have ht : Measurable[MeasurableSpace.comap (T ∘ V) inferInstance] (T ∘ V) :=
      measurable_iff_comap_le.mpr le_rfl
    exact (hg.measurable.comp ht).aestronglyMeasurable

/-- A finite iid sample in any injective order has the same product law. -/
theorem iid_reindex_law {ι κ : Type*} [Fintype κ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure E} {X : ι → Ω → E} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hl : ∀ i, μ.map (X i) = ν) {σ : κ → ι}
    (hs : Function.Injective σ) :
    μ.map (fun ω j ↦ X (σ j) ω) = Measure.pi (fun _ : κ ↦ ν) := by
  have h := hi.precomp hs
  rw [h.map_fun_eq_pi_map (fun i ↦ (hm (σ i)).aemeasurable)]
  simp only [hl]

/-- Integrate out an independent argument of a measurable response. The
spaces of the two inputs need no regular conditional probability kernels. -/
theorem condExp_independent_input {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → E} {Y : Ω → B} (hx : Measurable X) (hy : Measurable Y)
    (hi : IndepFun X Y μ) {f : E × B → ℝ} (hf : Measurable f)
    (hp : Integrable (fun w ↦ f (X w, Y w)) μ) :
    μ[fun w ↦ f (X w, Y w) | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun w ↦ ∫ y, f (X w, y) ∂μ.map Y := by
  let V := fun w ↦ (X w, Y w)
  have hv : Measurable V := hx.prodMk hy
  have hl : μ.map V = (μ.map X).prod (μ.map Y) :=
    hi.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable
  have hu : Integrable f ((μ.map X).prod (μ.map Y)) := by
    rw [← hl,integrable_map_measure hf.aestronglyMeasurable hv.aemeasurable]
    exact hp
  have hg := hf.stronglyMeasurable.integral_prod_right' (ν := μ.map Y)
  have ht := (integrable_map_measure hg.aestronglyMeasurable hx.aemeasurable).mp
    hu.integral_prod_left
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hx.comap_le hp
    (fun _ _ _ ↦ ht.integrableOn) ?_ ?_
  · rintro _ ⟨A, hA, rfl⟩ _
    have he : X ⁻¹' A = V ⁻¹' (A ×ˢ Set.univ) := by ext; simp [V]
    refine (setIntegral_map hA hg.aestronglyMeasurable hx.aemeasurable).symm.trans ?_
    rw [he, ← setIntegral_map (hA.prod MeasurableSet.univ) hf.aestronglyMeasurable
      hv.aemeasurable, hl, setIntegral_prod f hu.integrableOn]
    simp
  · exact (hg.comp_measurable (show Measurable[MeasurableSpace.comap X inferInstance] X from
      measurable_iff_comap_le.mpr le_rfl)).aestronglyMeasurable

end ELU
