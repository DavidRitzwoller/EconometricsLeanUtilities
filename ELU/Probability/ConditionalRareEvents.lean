/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.ConditionalApproximation

/-! Conditional event tails and their varying-space limit. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ProbabilityTheory Topology

namespace ELU

/-- Markov's inequality for a conditional event probability. -/
theorem conditional_event_tail_le {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {A : Set Ω} (hA : MeasurableSet[m₀] A) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |(μ⟦A | m⟧) ω|} ≤ μ.real A / ε := by
  have hn : 0 ≤ᵐ[μ] μ⟦A | m⟧ := condExp_nonneg
    (ae_of_all _ fun ω ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have h := mul_meas_ge_le_integral_of_nonneg hn integrable_condExp ε
  rw [integral_condExp hm,
    show (∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) = μ.real A from integral_indicator_one hA] at h
  have he : {ω | ε ≤ |(μ⟦A | m⟧) ω|} =ᵐ[μ] {ω | ε ≤ (μ⟦A | m⟧) ω} := by
    filter_upwards [hn] with ω hω
    simp only [abs_of_nonneg (show 0 ≤ (μ⟦A | m⟧) ω from hω)]
  rw [measureReal_def, measure_congr he, le_div_iff₀ hε, mul_comm]
  exact h

/-- Conditioning preserves rarity in probability on varying spaces. -/
theorem array_conditional_rare_events {Ω : ℕ → Type*} [m₀ : ∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {L : ℕ → Type*} [∀ n, MeasurableSpace (L n)]
    (Z : (n : ℕ) → Ω n → L n) (hZ : ∀ n, Measurable (Z n))
    (A : (n : ℕ) → Set (Ω n)) (hA : ∀ n, MeasurableSet (A n))
    (h : Tendsto (fun n ↦ μ n (A n)) atTop (𝓝 0)) :
    ArrayTendstoInProbabilityZero μ
      (fun n ↦ (μ n)⟦A n | MeasurableSpace.comap (Z n) inferInstance⟧) := by
  refine ⟨fun n ↦ integrable_condExp.aemeasurable, ?_⟩
  intro ε hε
  rw [← ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) ENNReal.zero_ne_top,
    ENNReal.toReal_zero]
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have hd : Tendsto (fun n ↦ (μ n).real (A n) / ε) atTop (𝓝 0) := by
    simpa [Function.comp_def, measureReal_def] using hr.div_const ε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun _ ↦ ENNReal.toReal_nonneg)
    (fun n ↦ conditional_event_tail_le (μ n) (hZ n).comap_le (hA n) hε)

end ELU
