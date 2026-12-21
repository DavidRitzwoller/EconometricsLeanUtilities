/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Distributions.FiniteMixture

/-!
# Passing a finite mixture comparison through common randomization
-/

@[expose] public section
open MeasureTheory Finset
open scoped BigOperators
namespace ELU

variable {Ω E S : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a : ℝ}

theorem abs_integral_sub_le [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ x, |f x - g x| ≤ a) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ a := by
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (C := a)
    (f := fun x ↦ f x - g x) (.of_forall fun x ↦ by simpa using h x)

variable [Fintype E] [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]

theorem layer_average_integrable (p : PMF S) {f : E → S → Ω → ℝ}
    (hf : ∀ e i, Integrable (f e i) μ) :
    Integrable (fun z ↦ 𝔼 e, ∫ i, f e i z ∂p.toMeasure) μ := by
  let := Fintype.ofFinite S
  simp only [Fintype.expect_eq_sum_div_card, PMF.integral_eq_sum, smul_eq_mul]
  exact (integrable_finsetSum _ fun e _ ↦ integrable_finsetSum _ fun i _ ↦
    (hf e i).const_mul _).div_const _

theorem layer_average_integral (p : PMF S) {f : E → S → Ω → ℝ}
    (hf : ∀ e i, Integrable (f e i) μ) :
    (∫ z, 𝔼 e, ∫ i, f e i z ∂p.toMeasure ∂μ) =
      𝔼 e, ∫ i, ∫ z, f e i z ∂μ ∂p.toMeasure := by
  let := Fintype.ofFinite S
  simp only [Fintype.expect_eq_sum_div_card, PMF.integral_eq_sum, smul_eq_mul]
  rw [integral_div, integral_finsetSum _ (fun e _ ↦ integrable_finsetSum _
    fun i _ ↦ (hf e i).const_mul _)]
  congr 1
  refine sum_congr rfl fun e _ ↦ ?_
  rw [integral_finsetSum _ (fun i _ ↦ (hf e i).const_mul _)]
  simp only [integral_const_mul]

theorem layer_average_compare [IsProbabilityMeasure μ] (p₀ p₁ : PMF S)
    {f : E → S → Ω → ℝ} (hf : ∀ e i, Integrable (f e i) μ)
    (h : ∀ z, |(𝔼 e, ∫ i, f e i z ∂p₁.toMeasure) -
      (𝔼 e, ∫ i, f e i z ∂p₀.toMeasure)| ≤ a) :
    |(𝔼 e, ∫ i, ∫ z, f e i z ∂μ ∂p₁.toMeasure) -
      (𝔼 e, ∫ i, ∫ z, f e i z ∂μ ∂p₀.toMeasure)| ≤ a := by
  rw [← layer_average_integral p₁ hf, ← layer_average_integral p₀ hf]
  exact abs_integral_sub_le (layer_average_integrable p₁ hf) (layer_average_integrable p₀ hf) h

end ELU
