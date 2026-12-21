/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianPrincipalLaw
public import ELU.Probability.Gaussian.Comparison.GaussianArrayComparison
public import ELU.Probability.Gaussian.Comparison.PrincipalPerturbation
import Mathlib.Tactic.Linarith

/-!
# Comparison for events on a fixed finite block of Gaussian rows
-/

@[expose] public section
open MeasureTheory Matrix Real Finset
namespace ELU

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  {A B : Matrix I I ℝ} {c e : ℝ}

/-- Perturb the covariance in each coordinate. The dimension times
the perturbation size has to be smaller than the lower spectral bound. -/
theorem centeredArrayLaw_eventCov (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hl : ∀ x : I → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * A i j * x j)
    (he : 0 ≤ e) (hd : ∀ i j, |B i j - A i j| ≤ e)
    (hc : (Fintype.card I : ℝ) * e < c)
    {E F : Set (J → I → ℝ)} (hm : MeasurableSet E) (hn : MeasurableSet F) :
    |eventCov (centeredArrayLaw J B) E F - eventCov (centeredArrayLaw J A) E F| ≤
      (9 / (2 * c)) * √(Fintype.card J : ℝ) * (Fintype.card I * e) := by
  classical
  have hc' : 0 < c := lt_of_le_of_lt (by positivity) hc
  have hp := posDef_of_quadratic_lower ha hc' hl
  have hq := posDef_of_quadratic_lower hb (sub_pos.mpr hc)
    (quadratic_lower_perturbation hl he hd)
  have ht := (gaussianArray_sample J hp.posSemidef).eventCov_distance
    (gaussianArray_sample J hq.posSemidef) hp hq hc' hl hm hn
  exact ht.trans (mul_le_mul_of_nonneg_left (frobenius_of_entry_bound he hd) (by positivity))

/-- A weighted Gram threshold event on two coordinates, with weak inequality. -/
def weightedGramEvent (w : J → ℝ) (δ : ℝ) (i k : I) : Set (J → I → ℝ) :=
  {x | δ ≤ |(∑ j, w j * (x j i * x j k)) / Fintype.card J|}

omit [Fintype I] [DecidableEq I] in
theorem measurableSet_weightedGramEvent (w : J → ℝ) (δ : ℝ) (i k : I) :
    MeasurableSet (weightedGramEvent w δ i k) := by
  apply measurableSet_le measurable_const
  fun_prop

/-- Indicator covariance in the canonical law on a specified index set. -/
noncomputable def weightedGramCov (w : J → ℝ) (δ : ℝ) (A : Matrix I I ℝ) (i j k l : I) : ℝ :=
  eventCov (centeredArrayLaw J A) (weightedGramEvent w δ i j) (weightedGramEvent w δ k l)

theorem abs_weightedGramCov_le_one (w : J → ℝ) (δ : ℝ) (A : Matrix I I ℝ) (i j k l : I) :
    |weightedGramCov w δ A i j k l| ≤ 1 := by
  have := centeredArrayLaw_probability J A
  exact (abs_eventCov_le_left _ _ _).trans measureReal_le_one

/-- Realize both events on the same Gaussian array. -/
theorem GaussianArray.weightedGramCov_eq [DecidableEq J] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → J → I → ℝ} (h : GaussianArray μ X A 1) (ha : A.PosSemidef)
    (w : J → ℝ) (δ : ℝ) (i j k l : I) :
    weightedGramCov w δ A i j k l =
      eventCov μ (X ⁻¹' weightedGramEvent w δ i j) (X ⁻¹' weightedGramEvent w δ k l) := by
  rw [weightedGramCov, ← h.law ha, eventCov_map h.joint.aemeasurable
    (measurableSet_weightedGramEvent _ _ _ _) (measurableSet_weightedGramEvent _ _ _ _)]

end ELU
