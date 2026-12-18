module

import ELU.Probability.EfronStein

open ELU MeasureTheory ProbabilityTheory

-- Observe coordinate zero and replace coordinate one.
example {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Fin 2 → Ω → E)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (f : (Fin 2 → E) → ℝ) (hf : Measurable f)
    (h2 : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 μ) :
    let Y := fun ω ↦ f (fun i ↦ X i ω)
    (∫ ω, (Y ω - μ[Y | MeasurableSpace.comap (X 0) inferInstance] ω) ^ 2 ∂μ) ≤
      replacementEnergy μ X f ∅ {1} / 2 := by
  have h := efronStein_conditional hm hi hf h2 {1} (fun x ↦ x 0) (measurable_pi_apply 0)
    (by simp [replaceBlock]) (by
      intro i hi'
      have he : i = 0 := by revert hi'; revert i; decide
      subst i
      exact measurable_iff_comap_le.mpr le_rfl)
  simpa only [Finset.sum_singleton] using h
