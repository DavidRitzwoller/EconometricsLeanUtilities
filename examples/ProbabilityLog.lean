import ELU.Asymptotics.StochasticOrder.ProbabilityLog

open ELU Filter Real MeasureTheory
open scoped Topology

-- Multiplying a vanishing benchmark by two preserves the leading logarithm.
-- The calculation uses arbitrary sample spaces and an arbitrary index filter.
example {T : Type*} {Ω : T → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : (i : T) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    {l : Filter T} {u : T → ℝ} (hu : ∀ i, 0 < u i)
    (hl : Tendsto (fun i ↦ log (u i)⁻¹) l atTop) :
    Tendsto (fun x ↦ log (2 * u x.1)⁻¹ / log (u x.1)⁻¹) (probabilityFilter μ l) (𝓝 1) := by
  refine probability_log_inv_ratio (v := fun i _ ↦ 2 * u i)
    (c := 2) (C := 2) (.of_forall hu) hl (by norm_num) (fun _ ↦ measurable_const) ?_
  simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := l))
