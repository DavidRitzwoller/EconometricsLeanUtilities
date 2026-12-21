/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Convergence

/-!
# Convergence in probability on varying sample spaces

A set of row-indexed observations belongs to the filter if its complement
has vanishing outer probability. This permits ordinary continuous mapping
arguments with no coupling across rows. Measurability enters separately
when passing to the random-variable interface.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace ELU

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]

/-- Events whose failure probability tends to zero along the array. -/
def arrayProbability (μ : (n : ℕ) → Measure (Ω n)) : Filter (Σ n, Ω n) where
  sets := {s | Tendsto (fun n ↦ μ n {w | (⟨n,w⟩ : Σ n, Ω n) ∉ s}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs hst
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ ↦ zero_le) (fun _ ↦ measure_mono fun _ h e ↦ h (hst e))
  inter_sets := by
    intro s t hs ht
    change Tendsto (fun n ↦ μ n {w | (⟨n,w⟩ : Σ n, Ω n) ∉ s}) atTop (𝓝 0) at hs
    change Tendsto (fun n ↦ μ n {w | (⟨n,w⟩ : Σ n, Ω n) ∉ t}) atTop (𝓝 0) at ht
    have h := hs.add ht
    rw [zero_add] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ zero_le) fun n ↦ le_trans (measure_mono ?_) (measure_union_le _ _)
    intro w hw
    exact not_and_or.mp hw

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- A high-probability assertion is a tail bound on its negation. -/
theorem eventually_arrayProbability {P : (Σ n, Ω n) → Prop} :
    (∀ᶠ x in arrayProbability μ, P x) ↔
      Tendsto (fun n ↦ μ n {w | ¬ P ⟨n,w⟩}) atTop (𝓝 0) := Iff.rfl

/-- The filter is proper on arrays of probability spaces. -/
theorem arrayProbability_neBot : (arrayProbability μ).NeBot := by
  refine ⟨fun he ↦ ?_⟩
  have hs : ∀ᶠ _ in arrayProbability μ, False := by rw [he]; simp
  have ht := (eventually_arrayProbability μ).mp hs
  simp only [not_false_eq_true, Set.ofPred_true, measure_univ] at ht
  exact one_ne_zero (tendsto_nhds_unique ht tendsto_const_nhds).symm

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- Deterministic limits lift by composition with the row index. -/
theorem arrayProbability_index : Tendsto Sigma.fst (arrayProbability μ) atTop := by
  refine tendsto_atTop.2 fun k ↦ (eventually_arrayProbability μ).2 ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  simp [hn]

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- Tail criterion with strict exceedances, including nonmeasurable functions. -/
theorem tendsto_arrayProbability_iff {X : (Σ n, Ω n) → ℝ} {c : ℝ} :
    Tendsto X (arrayProbability μ) (𝓝 c) ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ n {w | ε < |X ⟨n,w⟩ - c|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    have ht := (eventually_arrayProbability μ).mp (h ε hε)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ ↦ zero_le) (fun _ ↦ measure_mono fun w hw ↦ by
        rw [Set.mem_ofPred_eq, Real.dist_eq]
        exact not_lt.mpr (le_of_lt hw))
  · intro h ε hε
    apply (eventually_arrayProbability μ).mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h _ (half_pos hε)) (fun _ ↦ zero_le) fun _ ↦ measure_mono ?_
    intro w hw
    rw [Set.mem_ofPred_eq, Real.dist_eq, not_lt] at hw
    exact lt_of_lt_of_le (half_lt_self hε) hw

/-- At zero, restoring measurability gives the original array interface. -/
theorem array_tendsto_zero_iff_filter (X : (n : ℕ) → Ω n → ℝ)
    (hm : ∀ n, AEMeasurable (X n) (μ n)) :
    ArrayTendstoInProbabilityZero μ X ↔
      Tendsto (fun x ↦ X x.1 x.2) (arrayProbability μ) (𝓝 0) := by
  simp only [Metric.tendsto_nhds, eventually_arrayProbability, Real.dist_eq, sub_zero, not_lt]
  exact ⟨fun h ↦ h.tails, fun h ↦ ⟨hm,h⟩⟩

end ELU
