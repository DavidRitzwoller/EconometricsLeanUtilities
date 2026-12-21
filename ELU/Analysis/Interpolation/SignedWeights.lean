/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Ring

/-!
# Splitting a finite signed vector into probability laws
-/

@[expose] public section
open Finset MeasureTheory
namespace ELU

variable {I : Type*} [Fintype I]

theorem pmf_of_real_weights (w : I → ℝ) (hp : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∃ p : PMF I, ∀ i, (p i).toReal = w i := by
  have he : ∑ i, ENNReal.ofReal (w i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp i), hs, ENNReal.ofReal_one]
  exact ⟨PMF.ofFintype _ he, fun i ↦ ENNReal.toReal_ofReal (hp i)⟩

/-- Normalize the positive and negative parts by their common mass.
The same ordered pair represents the signed sum against every function. -/
theorem signedWeight_pair [MeasurableSpace I] [MeasurableSingletonClass I]
    (w : I → ℝ) {m : ℝ} (hm : 0 < m) (hz : ∑ i, w i = 0)
    (ha : ∑ i, |w i| = 2 * m) :
    ∃ p₀ p₁ : PMF I, ∀ f : I → ℝ,
      (∫ i, f i ∂p₁.toMeasure) - (∫ i, f i ∂p₀.toMeasure) = (∑ i, w i * f i) / m := by
  have hd : 0 < 2 * m := by positivity
  obtain ⟨p₀,h₀⟩ := pmf_of_real_weights (fun i ↦ (|w i| - w i) / (2 * m))
    (fun i ↦ div_nonneg (sub_nonneg.mpr (le_abs_self _)) hd.le)
    (by rw [← sum_div, sum_sub_distrib, hz, ha, sub_zero, div_self hd.ne'])
  obtain ⟨p₁,h₁⟩ := pmf_of_real_weights (fun i ↦ (|w i| + w i) / (2 * m))
    (fun i ↦ div_nonneg (neg_le_iff_add_nonneg.mp (neg_le_abs _)) hd.le)
    (by rw [← sum_div, sum_add_distrib, hz, ha, add_zero, div_self hd.ne'])
  refine ⟨p₀,p₁,fun f ↦ ?_⟩
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [h₁,h₀,smul_eq_mul,smul_eq_mul]
  ring

end ELU
