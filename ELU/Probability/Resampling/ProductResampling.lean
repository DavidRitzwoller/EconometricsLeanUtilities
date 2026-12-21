/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Resampling.SwapCoordinate
public import ELU.Probability.Distributions.MixtureComparison
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Ring

/-!
# Change one factor of a finite product law

Replace one coordinate with a fresh draw. A bound for every fixed
choice of the other coordinates then gives a bound under the product.
-/

@[expose] public section
open MeasureTheory Finset Function
namespace ELU

variable {S J : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]
  [Fintype J] [DecidableEq J]

theorem integral_pi_resample (μ ν : J → Measure S)
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    (i : J) (h : ∀ j, j ≠ i → μ j = ν j) (f : (J → S) → ℝ) :
    (∫ u, ∫ x, f (update u i x) ∂ν i ∂Measure.pi μ) = ∫ u, f u ∂Measure.pi ν := by
  let := Fintype.ofFinite S
  have he : (∫ u, f u ∂Measure.pi ν) =
      ∫ u, ∫ _x, f u ∂μ i ∂Measure.pi ν := by simp
  rw [he]
  have hi (ρ : J → Measure S) [∀ j, IsProbabilityMeasure (ρ j)] (u : J → S) :
      (Measure.pi ρ).real {u} = ∏ j, (ρ j).real {u j} := by
    simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [integral_fintype Integrable.of_finite, hi, smul_eq_mul, Finset.mul_sum]
  exact swapCoordinate_sum (fun j x ↦ (μ j).real {x}) (fun j x ↦ (ν j).real {x}) i
    (fun j hj ↦ by rw [h j hj]) f

theorem product_coordinate_compare (μ ν : J → Measure S)
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    (i : J) (h : ∀ j, j ≠ i → μ j = ν j) (f : (J → S) → ℝ) {a : ℝ}
    (hb : ∀ u, |(∫ x, f (update u i x) ∂ν i) - ∫ x, f (update u i x) ∂μ i| ≤ a) :
    |(∫ u, f u ∂Measure.pi ν) - ∫ u, f u ∂Measure.pi μ| ≤ a := by
  rw [← integral_pi_resample μ ν i h f, ← integral_pi_resample μ μ i (fun _ _ ↦ rfl) f]
  exact abs_integral_sub_le Integrable.of_finite Integrable.of_finite hb

theorem product_telescoping (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : (J → S) → ℝ) {a : ℝ}
    (h : ∀ i u, |(∫ x, f (update u i x) ∂ν) - ∫ x, f (update u i x) ∂μ| ≤ a) :
    |(∫ u, f u ∂Measure.pi (fun _ ↦ ν)) - ∫ u, f u ∂Measure.pi (fun _ ↦ μ)| ≤
      Fintype.card J * a := by
  let ρ (s : Finset J) (j : J) := if j ∈ s then ν else μ
  let P (s : Finset J) := ∫ u, f u ∂Measure.pi (ρ s)
  have hp (s : Finset J) (j : J) : IsProbabilityMeasure (ρ s j) := by
    unfold ρ
    split <;> infer_instance
  have ht (s : Finset J) : |P s - P ∅| ≤ s.card * a := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hd : |P (insert i s) - P s| ≤ a := by
        apply product_coordinate_compare (ρ s) (ρ (insert i s)) i _ f
        · simpa [ρ, hi] using h i
        · intro j hj
          simp [ρ, hj]
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      exact (abs_sub_le _ (P s) _).trans (add_le_add hd ih)
  simpa [P, ρ] using ht univ

end ELU
