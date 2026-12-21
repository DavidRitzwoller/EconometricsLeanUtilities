/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Derivatives.RowSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear part of a covariance of row-sign invariant events
-/

@[expose] public section
open MeasureTheory Matrix Finset Real
open scoped Matrix
namespace ELU

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  {E F : Set (J → I → ℝ)} {L H : Matrix I I ℝ} {p : I → ℝ}

/-- Coefficient of the variance change in row i for an event. -/
noncomputable def arrayScoreWeight (E : Set (J → I → ℝ)) (i : I) : ℝ :=
  ∑ j, ∫ y in E, arrayScoreEntry j i i y ∂centeredArrayLaw J 1

theorem RowSignInvariant.scoreMean (he : RowSignInvariant E) (hm : MeasurableSet E)
    (H : Matrix I I ℝ) :
    arrayScoreMean E H = ∑ i, H i i * arrayScoreWeight E i := by
  have hi (j : J) (i k : I) : Integrable (fun y ↦ H i k * arrayScoreEntry j i k y)
      ((centeredArrayLaw J 1).restrict E) :=
    ((arrayScoreEntry_integrable j i k).const_mul _).integrableOn
  have hj (j : J) (i : I) : Integrable (fun y ↦ ∑ k, H i k * arrayScoreEntry j i k y)
      ((centeredArrayLaw J 1).restrict E) := integrable_finsetSum _ fun k _ ↦ hi j i k
  unfold arrayScoreMean arrayScore arrayScoreWeight
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ fun i _ ↦ hj j i),
    Finset.sum_comm (f := fun i j ↦ H i i * _)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ (fun i _ ↦ hj j i)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun k _ ↦ hi j i k), sum_eq_single_of_mem i (mem_univ _)]
  · exact integral_const_mul _ _
  intro k _ hk
  rw [integral_const_mul, he.cross_integral hm j (Ne.symm hk), mul_zero]

theorem arrayScoreWeight_eq (he : RowSignInvariant E) (hm : MeasurableSet E) (i : I) :
    arrayScoreWeight E i = arrayScoreMean E (diagonal (Pi.single i 1)) := by
  rw [he.scoreMean hm]
  simp [Pi.single_apply]

/-- Coefficient of a row variance in the derivative of the event covariance. -/
noncomputable def arrayCovWeight (E F : Set (J → I → ℝ)) (i : I) : ℝ :=
  arrayScoreWeight (E ∩ F) i -
    (arrayScoreWeight E i * (centeredArrayLaw J 1).real F +
      (centeredArrayLaw J 1).real E * arrayScoreWeight F i)

theorem arrayCovWeight_rotate (he : RowSignInvariant E) (hf : RowSignInvariant F)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hl : L * Lᵀ = 1)
    (hd : Lᵀ * H * L = diagonal p) :
    diagonalCovMean (arrayFactor J L ⁻¹' E) (arrayFactor J L ⁻¹' F)
      1 (fun z : J × I ↦ p z.2) = ∑ i, H i i * arrayCovWeight E F i := by
  have hq (A : Set (J → I → ℝ)) (hA : MeasurableSet A) :
      diagonalProb (arrayFactor J L ⁻¹' A) 1 = (centeredArrayLaw J 1).real A := by
    rw [centeredArrayLaw_orthogonal J hl, diagonalProb, measureReal_def, measureReal_def,
      Measure.map_apply (measurable_arrayFactor J L) hA]
  rw [diagonalCovMean, ← Set.preimage_inter, ← arrayScoreMean_rotate (hm.inter hn) hl hd,
    ← arrayScoreMean_rotate hm hl hd, ← arrayScoreMean_rotate hn hl hd,
    (he.inter hf).scoreMean (hm.inter hn), he.scoreMean hm, hf.scoreMean hn, hq _ hm, hq _ hn,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ by unfold arrayCovWeight; ring

theorem arrayScoreWeight_bound (he : RowSignInvariant E) (hm : MeasurableSet E) (i : I) :
    |arrayScoreWeight E i| ≤ 8 * quadraticLevel (Fintype.card (J × I)) 1 := by
  let p : I → ℝ := Pi.single i 1
  have hl : (1 : Matrix I I ℝ) * (1 : Matrix I I ℝ)ᵀ = 1 := by simp
  have hd : (1 : Matrix I I ℝ)ᵀ * diagonal p * 1 = diagonal p := by simp
  rw [arrayScoreWeight_eq he hm, arrayScoreMean_rotate hm hl hd]
  have hp (z : J × I) : |p z.2 / (1 : J × I → ℝ) z| ≤ 1 := by
    simp only [p, Pi.single_apply, Pi.one_apply, div_one]
    split <;> simp
  have h := (diagonal_event_bounds (A := arrayFactor J 1 ⁻¹' E) (p := fun z ↦ p z.2)
    (fun _ ↦ one_pos) zero_le_one hp (le_refl 1)
    (exp_le_one_iff.mpr (by norm_num)) measureReal_le_one).1
  simpa only [mul_one] using! h

theorem arrayCovWeight_bound (he : RowSignInvariant E) (hf : RowSignInvariant F)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (i : I) :
    |arrayCovWeight E F i| ≤ 24 * quadraticLevel (Fintype.card (J × I)) 1 := by
  have := centeredArrayLaw_probability J (1 : Matrix I I ℝ)
  have hq (A : Set (J → I → ℝ)) : |(centeredArrayLaw J 1).real A| ≤ 1 := by
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have h1 := arrayScoreWeight_bound (he.inter hf) (hm.inter hn) i
  have h2 := (mul_le_of_le_one_right (abs_nonneg _) (hq F)).trans (arrayScoreWeight_bound he hm i)
  have h3 := (mul_le_of_le_one_left (abs_nonneg _) (hq E)).trans (arrayScoreWeight_bound hf hn i)
  unfold arrayCovWeight
  rw [← abs_mul] at h2 h3
  refine (abs_sub _ _).trans ((add_le_add h1
    ((abs_add_le _ _).trans (add_le_add h2 h3))).trans ?_)
  exact le_of_eq (by ring)

end ELU
