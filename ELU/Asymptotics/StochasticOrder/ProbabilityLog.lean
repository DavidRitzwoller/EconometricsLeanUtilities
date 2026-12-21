/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Asymptotics.StochasticOrder.ProbabilityFilter
public import ELU.Asymptotics.Rates.ComparableLog

/-!
# A random multiplicative comparison at a logarithmic scale
-/

@[expose] public section
open Filter MeasureTheory Real
open scoped Topology
namespace ELU

variable {T : Type*} {Ω : T → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : (i : T) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {l : Filter T} {u : T → ℝ} {v : (i : T) → Ω i → ℝ} {c C : ℝ}

theorem probability_log_inv_ratio
    (hu : ∀ᶠ i in l, 0 < u i) (hl : Tendsto (fun i ↦ log (u i)⁻¹) l atTop)
    (hc : 0 < c) (hm : ∀ i, Measurable (v i))
    (hv : Tendsto (fun i ↦ (μ i).real {x | c * u i ≤ v i x ∧ v i x ≤ C * u i}) l (𝓝 1)) :
    Tendsto (fun x ↦ log (v x.1 x.2)⁻¹ / log (u x.1)⁻¹) (probabilityFilter μ l) (𝓝 1) := by
  have he := probabilityFilter_index μ l
  refine tendsto_log_inv_ratio (C := C) (he.eventually hu) (hl.comp he) hc ?_
  exact (eventually_probabilityFilter_event μ l
    (P := fun x ↦ c * u x.1 ≤ v x.1 x.2 ∧ v x.1 x.2 ≤ C * u x.1)
    (fun i ↦ by
      change MeasurableSet (v i ⁻¹' Set.Icc (c * u i) (C * u i))
      exact (hm i) measurableSet_Icc)).mpr hv

end ELU
