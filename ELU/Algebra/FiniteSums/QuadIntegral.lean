/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FiniteSums.QuadCancellation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Passing unrestricted cancellation through expectation
-/

@[expose] public section
open MeasureTheory Finset
namespace ELU

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω}
  {f : I → I → I → I → Ω → ℝ}

theorem quadAverage_integral (hi : ∀ i j k l, Integrable (f i j k l) μ) :
    quadAverage (fun i j k l ↦ ∫ x, f i j k l x ∂μ) =
      ∫ x, quadAverage (fun i j k l ↦ f i j k l x) ∂μ := by
  have h₁ (i j k : I) : Integrable (fun x ↦ ∑ l, f i j k l x) μ :=
    integrable_finsetSum _ fun l _ ↦ hi i j k l
  have h₂ (i j : I) : Integrable (fun x ↦ ∑ k, ∑ l, f i j k l x) μ :=
    integrable_finsetSum _ fun k _ ↦ h₁ i j k
  have h₃ (i : I) : Integrable (fun x ↦ ∑ j, ∑ k, ∑ l, f i j k l x) μ :=
    integrable_finsetSum _ fun j _ ↦ h₂ i j
  unfold quadAverage
  rw [integral_div, integral_finsetSum _ (fun i _ ↦ h₃ i)]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ h₂ i j)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ (fun k _ ↦ h₁ i j k)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ (fun l _ ↦ hi i j k l)]

theorem quadAverage_integral_zero (hi : ∀ i j k l, Integrable (f i j k l) μ)
    (hz : ∀ᵐ x ∂μ, quadAverage (fun i j k l ↦ f i j k l x) = 0) :
    quadAverage (fun i j k l ↦ ∫ x, f i j k l x ∂μ) = 0 := by
  rw [quadAverage_integral hi]
  exact integral_eq_zero_of_ae hz

end ELU
