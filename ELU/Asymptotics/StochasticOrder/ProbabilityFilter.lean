/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.ArrayFilter
public import ELU.Asymptotics.StochasticOrder.EventBound
import Mathlib.Tactic.Linarith

/-!
# Convergence in probability along an arbitrary filter of sampling laws
-/

@[expose] public section
open MeasureTheory Filter
open scoped Topology
namespace ELU

variable {T : Type*} {Ω : T → Type*} [∀ t, MeasurableSpace (Ω t)]
  (μ : (t : T) → Measure (Ω t)) [∀ t, IsProbabilityMeasure (μ t)] (l : Filter T)

/-- A row-indexed event holds eventually if its complement has vanishing
outer probability. The sample space may vary with the row index. -/
def probabilityFilter : Filter (Σ t, Ω t) where
  sets := {s | Tendsto (fun t ↦ (μ t).real {x | (⟨t,x⟩ : Σ t, Ω t) ∉ s}) l (𝓝 0)}
  univ_sets := by
    simp only [Set.mem_ofPred_eq, Set.mem_univ, not_true_eq_false, Set.ofPred_false,
      measureReal_empty]
    exact tendsto_const_nhds
  sets_of_superset := by
    intro s t hs hst
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_mono fun _ h e ↦ h (hst e))
  inter_sets := by
    intro s t hs ht
    change Tendsto (fun i ↦ (μ i).real {x | (⟨i,x⟩ : Σ i, Ω i) ∉ s}) l (𝓝 0) at hs
    change Tendsto (fun i ↦ (μ i).real {x | (⟨i,x⟩ : Σ i, Ω i) ∉ t}) l (𝓝 0) at ht
    have h := hs.add ht
    rw [zero_add] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ measureReal_nonneg) fun i ↦ le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    exact fun _ h ↦ not_and_or.mp h

theorem eventually_probabilityFilter {P : (Σ t, Ω t) → Prop} :
    (∀ᶠ x in probabilityFilter μ l, P x) ↔
      Tendsto (fun t ↦ (μ t).real {x | ¬ P ⟨t,x⟩}) l (𝓝 0) := Iff.rfl

theorem probabilityFilter_index : Tendsto Sigma.fst (probabilityFilter μ l) l := by
  refine tendsto_def.mpr fun s hs ↦ (eventually_probabilityFilter μ l).mpr ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [hs] with t ht
  simp [ht]

theorem probabilityFilter_neBot [l.NeBot] : (probabilityFilter μ l).NeBot := by
  refine ⟨fun he ↦ ?_⟩
  have hs : ∀ᶠ _ in probabilityFilter μ l, False := by rw [he]; simp
  have ht := (eventually_probabilityFilter μ l).mp hs
  simp only [not_false_eq_true, Set.ofPred_true, probReal_univ] at ht
  exact one_ne_zero (tendsto_nhds_unique ht tendsto_const_nhds).symm

theorem tendsto_probabilityFilter_iff {X : (Σ t, Ω t) → ℝ} {c : ℝ} :
    Tendsto X (probabilityFilter μ l) (𝓝 c) ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun t ↦ (μ t).real {x | ε < |X ⟨t,x⟩ - c|}) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    have ht := (eventually_probabilityFilter μ l).mp (h ε hε)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_mono fun _ hw ↦ by
        rw [Set.mem_ofPred_eq, Real.dist_eq]
        exact not_lt.mpr (le_of_lt hw))
  · intro h ε hε
    apply (eventually_probabilityFilter μ l).mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h _ (half_pos hε)) (fun _ ↦ measureReal_nonneg) fun _ ↦ measureReal_mono ?_
    intro w hw
    rw [Set.mem_ofPred_eq, Real.dist_eq, not_lt] at hw
    exact lt_of_lt_of_le (half_lt_self hε) hw


theorem eventually_probabilityFilter_event {P : (Σ t, Ω t) → Prop}
    (hm : ∀ t, MeasurableSet {x | P ⟨t,x⟩}) :
    (∀ᶠ x in probabilityFilter μ l, P x) ↔
      Tendsto (fun t ↦ (μ t).real {x | P ⟨t,x⟩}) l (𝓝 1) := by
  rw [eventually_probabilityFilter]
  have he (t : T) : (μ t).real {x | ¬ P ⟨t,x⟩} = 1 - (μ t).real {x | P ⟨t,x⟩} :=
    probReal_compl_eq_one_sub (hm t)
  simp_rw [he]
  constructor
  · intro h
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  · intro h
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

theorem probabilityFilter_atTop {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (ν : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (ν n)] :
    probabilityFilter ν atTop = arrayProbability ν := by
  ext s
  change Tendsto (fun n ↦ (ν n).real {x | (⟨n,x⟩ : Σ n, Ω n) ∉ s}) atTop (𝓝 0) ↔
    Tendsto (fun n ↦ ν n {x | (⟨n,x⟩ : Σ n, Ω n) ∉ s}) atTop (𝓝 0)
  simp_rw [measureReal_def, ENNReal.tendsto_toReal_zero_iff (fun _ ↦ measure_ne_top _ _)]

end ELU
