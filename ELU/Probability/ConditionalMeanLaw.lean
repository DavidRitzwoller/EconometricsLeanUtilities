/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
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

end ELU
