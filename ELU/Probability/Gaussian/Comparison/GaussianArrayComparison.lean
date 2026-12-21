/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianArrayLaw
public import ELU.Probability.Distributions.EventCovarianceDistance
import ELU.Literature.GaussianTV.Theorem
import ELU.Probability.Gaussian.Likelihood.RelativeCovariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Comparison for replicated centered Gaussian vectors
-/

@[expose] public section
open MeasureTheory Matrix Real Finset
namespace ELU

variable {I J Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [Fintype I] [Fintype J] [DecidableEq J]
  {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → J → I → ℝ} {Y : Ω' → J → I → ℝ}
  {A C : Matrix I I ℝ} {c : ℝ}

/-- Each centered relative eigenvalue occurs with multiplicity equal to
the number of copies. -/
theorem GaussianArray.event_distance (h : GaussianArray μ X A 1) (g : GaussianArray ν Y C 1)
    (ha : A.PosDef) (hb : C.PosDef) (hc : 0 < c)
    (hl : ∀ x : I → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * A i j * x j)
    (E : Set (J → I → ℝ)) (he : MeasurableSet E) :
    |(ν.map Y).real E - (μ.map X).real E| ≤
      (3 / (2 * c)) * √(Fintype.card J : ℝ) * √(∑ i, ∑ j, ((C - A) i j) ^ 2) := by
  classical
  obtain ⟨L,u,hu,hl0,hl1,hs⟩ := relative_covariance_factors ha hb hc.le hl
  have h0 : L * diagonal (1 : I → ℝ) * Lᵀ = A := by
    rw [diagonal_one', Matrix.mul_one, hl0]
  rw [g.factor_law (fun i ↦ (hu i).le) hl1, h.factor_law (fun _ ↦ zero_le_one) h0,
    measureReal_def, measureReal_def, Measure.map_apply (measurable_arrayFactor J L) he,
    Measure.map_apply (measurable_arrayFactor J L) he]
  have ht := gaussian_tv_upper (J × I) (fun p ↦ u p.2) (fun p ↦ hu p.2)
    (arrayFactor J L ⁻¹' E) (measurable_arrayFactor J L he)
  refine (ht.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))).trans ?_
  simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul]
  rw [sqrt_mul (by positivity)]
  have hs' := Real.sqrt_le_sqrt hs
  rw [sqrt_mul (sq_nonneg c), sqrt_sq hc.le] at hs'
  calc
    _ = (3 / (2 * c)) * √(Fintype.card J : ℝ) * (c * √(∑ i, (u i - 1) ^ 2)) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hs' (by positivity)

/-- Compare the covariance of two arbitrary measurable event indicators. -/
theorem GaussianArray.eventCov_distance (h : GaussianArray μ X A 1) (g : GaussianArray ν Y C 1)
    (ha : A.PosDef) (hb : C.PosDef) (hc : 0 < c)
    (hl : ∀ x : I → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * A i j * x j)
    {E F : Set (J → I → ℝ)} (he : MeasurableSet E) (hf : MeasurableSet F) :
    |eventCov (ν.map Y) E F - eventCov (μ.map X) E F| ≤
      (9 / (2 * c)) * √(Fintype.card J : ℝ) * √(∑ i, ∑ j, ((C - A) i j) ^ 2) := by
  have := (Measure.isProbabilityMeasure_map_iff h.joint.aemeasurable).mpr
    h.joint.isProbabilityMeasure
  have := (Measure.isProbabilityMeasure_map_iff g.joint.aemeasurable).mpr
    g.joint.isProbabilityMeasure
  apply (eventCov_distance_le (h.event_distance g ha hb hc hl) he hf).trans
  exact le_of_eq (by ring)

end ELU
