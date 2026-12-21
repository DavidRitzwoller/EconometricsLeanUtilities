/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Resampling.ProductResampling

/-!
# Telescoping with independent uniform labels

The comparison at a single coordinate averages over both its label
and its draw. Other coordinates may be fixed at arbitrary values.
-/

@[expose] public section
open MeasureTheory Finset Function
open scoped BigOperators
namespace ELU

variable {S E J : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]
  [Fintype E] [Nonempty E] [Fintype J] [DecidableEq J]

theorem integral_expect_update (μ : Measure S) [IsProbabilityMeasure μ]
    (i : J) (f : S → (J → E) → ℝ) :
    (∫ x, 𝔼 v, f x v ∂μ) = 𝔼 v, 𝔼 e, ∫ x, f x (update v i e) ∂μ := by
  rw [expect_update i (fun v ↦ ∫ x, f x v ∂μ)]
  simp only [Fintype.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]

theorem layer_telescoping (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : (J → S) → (J → E) → ℝ) {a : ℝ}
    (h : ∀ i u v, |(𝔼 e, ∫ x, f (update u i x) (update v i e) ∂ν) -
      (𝔼 e, ∫ x, f (update u i x) (update v i e) ∂μ)| ≤ a) :
    |(∫ u, 𝔼 v, f u v ∂Measure.pi (fun _ ↦ ν)) -
      ∫ u, 𝔼 v, f u v ∂Measure.pi (fun _ ↦ μ)| ≤ Fintype.card J * a := by
  refine product_telescoping μ ν (fun u ↦ 𝔼 v, f u v) (fun i u ↦ ?_)
  rw [integral_expect_update ν i (fun x ↦ f (update u i x)),
    integral_expect_update μ i (fun x ↦ f (update u i x)), ← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun v _ ↦ h i u v)

end ELU
