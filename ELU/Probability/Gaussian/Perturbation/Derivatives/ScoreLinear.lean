/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Derivatives.RowSign

/-!
# Linearity of fixed-event Gaussian scores
-/

@[expose] public section
open MeasureTheory Matrix Finset
namespace ELU

variable {D I : Type*} [Fintype I] [DecidableEq I] [Fintype D]
  {E : Set (D → I → ℝ)} {H K : Matrix I I ℝ}

theorem arrayScore_integrable (H : Matrix I I ℝ) :
    Integrable (arrayScore (J := D) H) (centeredArrayLaw D 1) := by
  exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun k _ ↦ (arrayScoreEntry_integrable j i k).const_mul _

theorem arrayScore_neg (H : Matrix I I ℝ) (y : D → I → ℝ) :
    arrayScore H (-y) = arrayScore H y := by
  simp only [arrayScore, arrayScoreEntry, Pi.neg_apply, neg_mul_neg]

theorem arrayScoreMean_zero (E : Set (D → I → ℝ)) :
    arrayScoreMean E 0 = 0 := by simp [arrayScoreMean, arrayScore]

theorem arrayScoreMean_add (E : Set (D → I → ℝ)) (H K : Matrix I I ℝ) :
    arrayScoreMean E (H + K) = arrayScoreMean E H + arrayScoreMean E K := by
  simp only [arrayScoreMean, arrayScore, Matrix.add_apply, add_mul, sum_add_distrib]
  exact integral_add (arrayScore_integrable H).integrableOn (arrayScore_integrable K).integrableOn

theorem arrayScoreMean_smul (E : Set (D → I → ℝ)) (a : ℝ) (H : Matrix I I ℝ) :
    arrayScoreMean E (a • H) = a * arrayScoreMean E H := by
  simp only [arrayScoreMean, arrayScore, Matrix.smul_apply, smul_eq_mul,
    mul_assoc, ← mul_sum, integral_const_mul]

theorem arrayScoreMean_sub (E : Set (D → I → ℝ)) (H K : Matrix I I ℝ) :
    arrayScoreMean E (H - K) = arrayScoreMean E H - arrayScoreMean E K := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ K, arrayScoreMean_add, arrayScoreMean_smul,
    neg_one_mul, sub_eq_add_neg]

end ELU
