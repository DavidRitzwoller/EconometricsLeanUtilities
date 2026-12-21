/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalCovariance
public import ELU.Probability.Gaussian.Arrays.GaussianPrincipalLaw
public import ELU.Algebra.Projections.CenteredQuadratic
import Mathlib.Tactic.Ring

/-!
# The Gaussian covariance score at identity

For each column the score is half the difference between the
directional quadratic form and its trace. An orthogonal change of
coordinates gives the likelihood score in the eigenbasis.
-/

@[expose] public section
open Matrix Finset MeasureTheory
open scoped Matrix
namespace ELU

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  {H L : Matrix I I ℝ} {p : I → ℝ}

/-- The centered product for one entry and one column. -/
noncomputable def arrayScoreEntry (j : J) (i k : I) (y : J → I → ℝ) : ℝ :=
  (y j i * y j k - (1 : Matrix I I ℝ) i k) / 2

/-- Score at the identity in the direction of a covariance perturbation. -/
noncomputable def arrayScore (H : Matrix I I ℝ) (y : J → I → ℝ) : ℝ :=
  ∑ j, ∑ i, ∑ k, H i k * arrayScoreEntry j i k y

omit [Fintype I] [Fintype J] in
theorem measurable_arrayScoreEntry (j : J) (i k : I) :
    Measurable (arrayScoreEntry j i k) := by unfold arrayScoreEntry; fun_prop

theorem measurable_arrayScore (H : Matrix I I ℝ) :
    Measurable (arrayScore (J := J) H) := by unfold arrayScore arrayScoreEntry; fun_prop

omit [Fintype J] in
theorem arrayScore_column (H : Matrix I I ℝ) (y : J → I → ℝ) (j : J) :
    (∑ i, ∑ k, H i k * arrayScoreEntry j i k y) =
      ((∑ i, ∑ k, y j i * H i k * y j k) - H.trace) / 2 := by
  simp only [arrayScoreEntry, ← mul_div_assoc, ← Finset.sum_div, mul_sub, sum_sub_distrib]
  congr 1
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true,
    Matrix.trace, Matrix.diag_apply]
  congr 1
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ by ring

theorem arrayScore_rotate (hl : L * Lᵀ = 1) (hd : Lᵀ * H * L = diagonal p)
    (x : J × I → ℝ) :
    arrayScore H (arrayFactor J L x) =
      diagonalScore 1 (fun z : J × I ↦ p z.2) x := by
  have ht : H.trace = ∑ i, p i := by
    have he := congrArg Matrix.trace hd
    rw [trace_mul_cycle, hl, Matrix.one_mul, trace_diagonal] at he
    exact he
  unfold diagonalScore arrayScore
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [arrayScore_column, ht]
  have he := congruence_quadratic Lᵀ H (fun i ↦ x (j,i))
  rw [transpose_transpose, hd] at he
  change ((∑ i, ∑ k, (L *ᵥ (fun i ↦ x (j,i))) i * H i k *
    (L *ᵥ (fun i ↦ x (j,i))) k) - _) / 2 = _
  rw [← he]
  simp only [diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ,
    ite_true, Pi.one_apply, mul_one, div_one, ← sum_sub_distrib, Finset.sum_div]
  exact sum_congr rfl fun i _ ↦ by ring

theorem centeredArrayLaw_orthogonal (J : Type*) [Fintype J]
    (hl : L * Lᵀ = 1) :
    centeredArrayLaw J (1 : Matrix I I ℝ) =
      (diagonalNormal 1).map (arrayFactor J L) := by
  classical
  exact (gaussianArray_sample J (A := (1 : Matrix I I ℝ)) .one).factor_law
    (u := 1) (L := L) (fun _ ↦ zero_le_one) (by rw [diagonal_one', Matrix.mul_one, hl])

/-- Integral of the directional score at identity over a fixed event. -/
noncomputable def arrayScoreMean (E : Set (J → I → ℝ)) (H : Matrix I I ℝ) : ℝ :=
  ∫ y in E, arrayScore H y ∂centeredArrayLaw J 1

theorem arrayScoreMean_rotate {E : Set (J → I → ℝ)} (hE : MeasurableSet E)
    (hl : L * Lᵀ = 1) (hd : Lᵀ * H * L = diagonal p) :
    arrayScoreMean E H =
      diagonalMean (arrayFactor J L ⁻¹' E) 1 (fun z : J × I ↦ p z.2) := by
  rw [arrayScoreMean, centeredArrayLaw_orthogonal J hl,
    setIntegral_map hE (measurable_arrayScore H).aestronglyMeasurable
      (measurable_arrayFactor J L).aemeasurable]
  simp_rw [arrayScore_rotate hl hd]
  rfl

end ELU
