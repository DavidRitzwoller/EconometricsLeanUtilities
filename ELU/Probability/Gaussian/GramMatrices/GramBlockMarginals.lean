/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Comparison.GaussianBlockComparison
public import ELU.Probability.Gaussian.GramMatrices.Comparison.GaussianGramPerturbation
import ELU.Algebra.Projections.ProjectionBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Marginal probabilities and symmetries of weighted Gram events
-/

@[expose] public section
open MeasureTheory Matrix Real Set
namespace ELU

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  {d : ℕ} {A : Matrix I I ℝ} {a c R L : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem weightedGramEvent_swap (w : J → ℝ) (δ : ℝ) (i j : I) :
    weightedGramEvent w δ i j = weightedGramEvent w δ j i := by
  ext x
  simp only [weightedGramEvent, Set.mem_ofPred_eq, mul_comm (x _ i) (x _ j)]

theorem weightedGramCov_left (w : J → ℝ) (δ : ℝ) (A : Matrix I I ℝ) (i j k l : I) :
    weightedGramCov w δ A i j k l = weightedGramCov w δ A j i k l := by
  unfold weightedGramCov
  rw [weightedGramEvent_swap w δ i j]

theorem weightedGramCov_right (w : J → ℝ) (δ : ℝ) (A : Matrix I I ℝ) (i j k l : I) :
    weightedGramCov w δ A i j k l = weightedGramCov w δ A i j l k := by
  unfold weightedGramCov
  rw [weightedGramEvent_swap w δ k l]

theorem weightedGramCov_comm (w : J → ℝ) (δ : ℝ) (A : Matrix I I ℝ) (i j k l : I) :
    weightedGramCov w δ A i j k l = weightedGramCov w δ A k l i j := by
  unfold weightedGramCov eventCov
  rw [inter_comm, mul_comm]

theorem weightedGramEvent_probability (ha : A.PosSemidef) (w : Fin d → ℝ)
    (δ : ℝ) (i j : I) :
    (centeredArrayLaw (Fin d) A).real (weightedGramEvent w δ i j) =
      gaussianGramTail w δ √(A i i * A j j) (A i j / √(A i i * A j j)) := by
  have h := gaussianArray_sample (Fin d) ha
  rw [← h.law ha, measureReal_def, Measure.map_apply_of_aemeasurable h.joint.aemeasurable
    (measurableSet_weightedGramEvent _ _ _ _)]
  simpa only [Set.preimage_ofPred_eq, weightedGramEvent, Fintype.card_fin, measureReal_def] using
    h.gram_tail w i j δ

theorem abs_weightedGramCov_le_tail (ha : A.PosSemidef) (w : Fin d → ℝ)
    (δ : ℝ) (i j k l : I) :
    |weightedGramCov w δ A i j k l| ≤
      gaussianGramTail w δ √(A i i * A j j) (A i j / √(A i i * A j j)) := by
  have := centeredArrayLaw_probability (Fin d) A
  rw [← weightedGramEvent_probability ha]
  exact abs_eventCov_le_left _ _ _

/-- Apply the forward direction of the log probability comparison. -/
theorem gaussianGramTail_growth (w : Fin d → ℝ) (δ : ℝ)
    (hr : |a - 1| + |c| ≤ R) (hR : R ≤ 1 / 2) (hL : 1 ≤ L) :
    gaussianGramTail w δ a (c / a) + exp (-L) ≤
      (gaussianGramTail w δ 1 0 + exp (-L)) * exp (16 * R * quadraticLevel d L) := by
  obtain ⟨hu,hv⟩ := gram_variance_steps_unit hr hR
  have ha : 1 / 2 ≤ a - |c| := by linarith [neg_le_abs (a - 1)]
  rw [gaussianGramTail_independent w δ one_pos, gaussianGramTail_covariance w δ
    (by linarith [neg_le_abs c]) (by linarith [le_abs_self c]), show 16 * R = 8 * (2 * R) by ring]
  simpa only [variancePath_one] using
    (varianceProb_transport_path (measurableSet_gramEvent w δ) hu hv hL
      (right_mem_Icc.mpr zero_le_one)).1

/-- A marginal within R entrywise of the identity, along any path of
covariances, obeys the same envelope. -/
theorem gram_tail_entry_growth (w : Fin d → ℝ) (δ : ℝ) {u v : ℝ}
    (hu : |u - 1| ≤ R) (hv : |v - 1| ≤ R) (hc : |c| ≤ R)
    (hR : R ≤ 1 / 4) (hL : 1 ≤ L) :
    gaussianGramTail w δ √(u * v) (c / √(u * v)) ≤
      (gaussianGramTail w δ 1 0 + exp (-L)) * exp (32 * R * quadraticLevel d L) := by
  have hm := geometric_mean_close (by linarith : R ≤ 1 / 2) hu hv
  have hh := gaussianGramTail_growth w δ (add_le_add hm hc) (by linarith) hL
  rw [show 16 * (R + R) = 32 * R by ring] at hh
  exact (le_add_of_nonneg_right (exp_pos _).le).trans hh

end ELU
