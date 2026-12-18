module

import ELU.Probability.WeightedProjection
import Mathlib.Tactic.NormNum

open MeasureTheory Finset ELU

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : MemLp f 2 μ) (hz : (∫ ω, f ω ∂μ) = 0) :
    (∫ ω, (∑ _i : Fin 2, f ω) ^ 2 ∂μ) ≤ 4 * ∫ ω, f ω ^ 2 ∂μ := by
  have h := weighted_centered_sum_second (μ := μ) (C := 2) (univ : Finset (Fin 2))
    (fun _ ↦ ({()} : Finset Unit)) (fun _ ↦ ⊥) (fun _ ↦ bot_le)
    (fun _ ↦ f) (fun _ ↦ 1) (fun _ ↦ ∫ ω, f ω ^ 2 ∂μ)
    (fun _ _ ↦ hf) (by simp) (by simp [condExp_bot, hz]) (by simp)
    (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (by simp) (by simp)
  refine h.trans_eq ?_
  simp
  ring
