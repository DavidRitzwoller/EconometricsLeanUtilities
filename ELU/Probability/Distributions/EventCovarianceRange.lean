/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Comparison.GaussianBlockComparison
import Mathlib.Tactic.Linarith

/-!
# Uniform bounds for changes in indicator covariance
-/

@[expose] public section
open MeasureTheory
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Bound the absolute covariance by the smaller of the probabilities
of the first event and its complement. -/
theorem abs_eventCov_le_half (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Set Ω) {t : Set Ω} (ht : MeasurableSet t) :
    |eventCov μ s t| ≤ 1 / 2 := by
  have h := abs_eventCov_le_left μ s t
  have hst := measureReal_union_add_inter (μ := μ) (s := s) ht
  have hu := measureReal_le_one (μ := μ) (s := s ∪ t)
  have hi := measureReal_mono (μ := μ) (Set.inter_subset_right (s := s) (t := t))
  have hs := sub_nonneg.mpr (measureReal_le_one (μ := μ) (s := s))
  have ht' := sub_nonneg.mpr (measureReal_le_one (μ := μ) (s := t))
  have he : |eventCov μ s t| ≤ 1 - μ.real s := by
    unfold eventCov
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · linarith only [hi, mul_nonneg hs ht']
    · linarith only [hst, hu, mul_nonneg hs (measureReal_nonneg (μ := μ) (s := t))]
  linarith only [h, he]

theorem weightedGramCov_sub_le_one {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (w : J → ℝ) (δ : ℝ) (A B : Matrix I I ℝ) (i j k l : I) :
    |weightedGramCov w δ A i j k l - weightedGramCov w δ B i j k l| ≤ 1 := by
  have := centeredArrayLaw_probability J A
  have := centeredArrayLaw_probability J B
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add (abs_eventCov_le_half _ _ (measurableSet_weightedGramEvent _ _ _ _))
    (abs_eventCov_le_half _ _ (measurableSet_weightedGramEvent _ _ _ _))).trans_eq (by norm_num)

end ELU
