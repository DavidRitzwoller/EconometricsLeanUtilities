module

import ELU.Probability.ConditionalMeanLaw

open ELU MeasureTheory ProbabilityTheory

-- Two outcomes with the same joint law with a common regressor have the
-- same conditional expectation even when the outcomes differ pointwise.
example {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E} {Y Z : Ω → ℝ}
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (hi : Integrable Y μ)
    (hl : μ.map (fun ω ↦ (X ω, Y ω)) = μ.map (fun ω ↦ (X ω, Z ω))) :
    μ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      μ[Z | MeasurableSpace.comap X inferInstance] := by
  let V := fun ω ↦ (X ω, Y ω)
  have hv : Measurable V := hx.prodMk hy
  have h : Integrable Prod.snd (μ.map V) :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable hv.aemeasurable).mpr hi
  let _ : IsProbabilityMeasure (μ.map V) := ⟨by
    rw [Measure.map_apply hv MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨g, _, he⟩ := exists_common_condExp (Ω := Ω) (μ.map V) measurable_fst measurable_snd h
  exact (he μ V hv rfl).symm.trans (he μ _ (hx.prodMk hz) hl.symm)
