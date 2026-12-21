/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Asymptotics.StochasticOrder.ProbabilityFilter
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Transferring convergence in probability to another realization of the data
-/

@[expose] public section
open MeasureTheory Filter
open scoped Topology
namespace ELU

variable {T : Type*} {Ω E : T → Type*} [∀ t, MeasurableSpace (Ω t)]
  [∀ t, MeasurableSpace (E t)] {μ : (t : T) → Measure (Ω t)}
  {ν : (t : T) → Measure (E t)} [∀ t, IsProbabilityMeasure (μ t)]
  [∀ t, IsProbabilityMeasure (ν t)] {l : Filter T} {c : ℝ}

/-- The new space may carry additional information. The statistic only
uses the data, whose law stays fixed at each index. -/
theorem tendsto_probabilityFilter_pullback {D : (t : T) → Ω t → E t}
    (hd : ∀ t, MeasurePreserving (D t) (μ t) (ν t)) {X : (t : T) → E t → ℝ}
    (hx : ∀ t, Measurable (X t))
    (h : Tendsto (fun x ↦ X x.1 x.2) (probabilityFilter ν l) (𝓝 c)) :
    Tendsto (fun x ↦ X x.1 (D x.1 x.2)) (probabilityFilter μ l) (𝓝 c) := by
  rw [tendsto_probabilityFilter_iff] at h ⊢
  intro ε hε
  refine (h ε hε).congr fun t ↦ ?_
  have hm : MeasurableSet {x | ε < |X t x - c|} :=
    measurableSet_lt measurable_const ((hx t).sub_const c).norm
  exact ((hd t).measureReal_preimage hm.nullMeasurableSet).symm

end ELU
