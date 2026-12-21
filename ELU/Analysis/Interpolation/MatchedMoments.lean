/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Interpolation.LobattoMoments
public import ELU.Analysis.Interpolation.SignedWeights
import Mathlib.Tactic.Linarith

/-!
# Probability measures with matched higher moments

The finite indexing of the nodes is retained for products of the
laws. Their pushforwards to the real line are supported on [0,1].
-/

@[expose] public section
open MeasureTheory
namespace ELU

variable {I : Type*} [MeasurableSpace I] {L : ℕ}

/-- Equal moments from two through L with an exact signed gap in means. -/
structure MatchedMoments (L : ℕ) (x : I → ℝ) (μ₀ μ₁ : Measure I) : Prop where
  range : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1
  gap : (∫ i, x i ∂μ₁) - (∫ i, x i ∂μ₀) = 1 / (L : ℝ) ^ 2
  same : ∀ k : ℕ, 2 ≤ k → k ≤ L → (∫ i, x i ^ k ∂μ₁) = ∫ i, x i ^ k ∂μ₀

theorem lobatto_pair (hL : 1 ≤ L) :
    ∃ p₀ p₁ : PMF (Fin (L + 1)),
      MatchedMoments L (fun i : Fin (L + 1) ↦ lobatto L i) p₀.toMeasure p₁.toMeasure := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L from hL)
  obtain ⟨p₀,p₁,h⟩ := signedWeight_pair (lobattoSigned L) (sq_pos_of_pos hl)
    (lobattoSigned_zero hL) (lobattoSigned_abs hL)
  refine ⟨p₀,p₁,fun i ↦ lobatto_mem L i,?_,?_⟩
  · have he := lobattoSigned_moment hL hL
    simp only [pow_one, ite_true] at he
    rw [h, he]
  · intro k hk hl'
    apply sub_eq_zero.mp
    rw [h, lobattoSigned_moment hL hl', ite_eq_right (by omega : k ≠ 1), zero_div]

/-- The actual probability measures on the real line, including
the endpoints of the unit interval. -/
theorem positive_moment_pair (hL : 1 ≤ L) :
    ∃ μ₀ μ₁ : Measure ℝ, IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure μ₁ ∧
      μ₀ (Set.Icc 0 1) = 1 ∧ μ₁ (Set.Icc 0 1) = 1 ∧
      (∫ x, x ∂μ₁) - (∫ x, x ∂μ₀) = 1 / (L : ℝ) ^ 2 ∧
      ∀ k : ℕ, 2 ≤ k → k ≤ L → (∫ x, x ^ k ∂μ₁) = ∫ x, x ^ k ∂μ₀ := by
  obtain ⟨p₀,p₁,h⟩ := lobatto_pair hL
  let f : Fin (L + 1) → ℝ := fun i ↦ lobatto L i
  have hm := measurable_of_finite f
  have hp (p : PMF (Fin (L + 1))) : IsProbabilityMeasure (p.toMeasure.map f) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hv (p : PMF (Fin (L + 1))) : p.toMeasure.map f (Set.Icc 0 1) = 1 := by
    rw [Measure.map_apply hm measurableSet_Icc,
      Set.preimage_eq_univ_iff.mpr (by rintro _ ⟨i,rfl⟩; exact h.range i), measure_univ]
  refine ⟨_,_,hp p₀,hp p₁,hv p₀,hv p₁,?_,?_⟩
  · rw [integral_map_of_stronglyMeasurable hm (f := fun z : ℝ ↦ z) stronglyMeasurable_id,
      integral_map_of_stronglyMeasurable hm (f := fun z : ℝ ↦ z) stronglyMeasurable_id]
    exact h.gap
  · intro k hk hl
    have ht : StronglyMeasurable (fun z : ℝ ↦ z ^ k) := (continuous_id.pow k).stronglyMeasurable
    rw [integral_map_of_stronglyMeasurable hm ht, integral_map_of_stronglyMeasurable hm ht]
    exact h.same k hk hl

end ELU
