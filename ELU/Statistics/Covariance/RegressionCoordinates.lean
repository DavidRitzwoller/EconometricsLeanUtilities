/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Covariance.RegressionBound
public import ELU.Probability.Gaussian.Concentration.GaussianCoordinateTail
public import ELU.Probability.Gaussian.Arrays.GaussianVector

/-!
# Gaussian coordinates used by population regression
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Real Finset
open scoped Matrix
namespace ELU

variable {Ω J K : Type*} [MeasurableSpace Ω] [Fintype K]
  {μ : Measure Ω} {X : Ω → J → ℝ} {B : Matrix J J ℝ} {D L C r : ℝ}

theorem GaussianVector.selected_squares [Finite J] (h : GaussianVector μ X B) (f : K → J)
    (hd : 0 < D) (hl : 0 ≤ L) (hv : ∀ k, B (f k) (f k) ≤ D) :
    μ.real {ω | ¬∀ k, X ω (f k) ^ 2 ≤ 2 * D * L} ≤
      Fintype.card K * (2 * exp (-L)) := by
  let := Fintype.ofFinite J
  have := h.joint.isProbabilityMeasure
  have hp (k : K) : μ.real {ω | ¬ X ω (f k) ^ 2 ≤ 2 * D * L} ≤ 2 * exp (-L) := by
    have ht := gaussian_abs_tail (h.joint.eval (f k)) (h.mean (f k)) hd
      ((h.variance (f k)).trans_le (hv k)) (sqrt_nonneg (2 * D * L))
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * D * L),
      show -(2 * D * L) / (2 * D) = -L by field_simp] at ht
    refine le_trans (measureReal_mono ?_) ht
    intro ω ho
    exact Real.sqrt_le_iff.mpr ⟨abs_nonneg _, by rw [sq_abs]; exact (not_le.mp ho).le⟩
  have hu := measureReal_iUnion_fintype_le (μ := μ) (fun k ↦ {ω | ¬ X ω (f k) ^ 2 ≤ 2 * D * L})
  have hb := sum_le_sum (s := univ) fun k _ ↦ hp k
  rw [sum_const, card_univ, nsmul_eq_mul] at hb
  exact (measureReal_mono (fun _ hω ↦ Set.mem_iUnion.mpr (not_forall.mp hω))).trans (hu.trans hb)

/-- Joint control of selected coordinates and the coefficient inner
products. The probability cost is linear in the size of the selection. -/
theorem GaussianVector.regression_coordinates [Fintype J] (h : GaussianVector μ X B) (f : K → J)
    {P : Matrix J K ℝ} (hp : EuclideanBound P r) (hc : 0 ≤ C)
    (hu : ∀ x : J → ℝ, (∑ j, ∑ l, x j * B j l * x l) ≤ C * ∑ j, x j ^ 2)
    (hd : 0 < D) (hl : 0 ≤ L) (hv : ∀ k, B (f k) (f k) ≤ D)
    (hD : C * r ^ 2 ≤ D) :
    μ.real {ω | ¬((∀ k, X ω (f k) ^ 2 ≤ 2 * D * L) ∧
      ∀ k, (Pᵀ *ᵥ X ω) k ^ 2 ≤ 2 * D * L)} ≤ 4 * Fintype.card K * exp (-L) := by
  have := h.joint.isProbabilityMeasure
  have h1 := h.selected_squares f hd hl hv
  have h2 := (h.mulVec Pᵀ).selected_squares id hd hl (fun k ↦ by
    rw [transpose_transpose]
    exact (hp.congruence_diagonal hc hu k).trans hD)
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add h1 h2).trans_eq (by ring)))
  intro ω ho
  exact not_and_or.mp ho

end ELU
