/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Derivatives.ArrayScore
public import ELU.Probability.Gaussian.Comparison.GaussianBlockComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Row signs and the covariance score

Changing the sign of any row preserves an absolute Gram threshold.
At identity each centered cross product then integrates to zero over
the event.
-/

@[expose] public section
open Matrix Finset MeasureTheory
open scoped Matrix
namespace ELU

variable {I J : Type*} {E F : Set (J → I → ℝ)}

/-- An event invariant under simultaneous sign changes within rows. -/
def RowSignInvariant (E : Set (J → I → ℝ)) : Prop :=
  ∀ s : I → ℝ, (∀ i, s i ^ 2 = 1) → ∀ y : J → I → ℝ,
    (fun j i ↦ s i * y j i) ∈ E ↔ y ∈ E

theorem RowSignInvariant.inter (he : RowSignInvariant E) (hf : RowSignInvariant F) :
    RowSignInvariant (E ∩ F) :=
  fun s hs y ↦ and_congr (he s hs y) (hf s hs y)

variable [Fintype J]

theorem rowSignInvariant_weightedGramEvent (w : J → ℝ) (δ : ℝ) (i k : I) :
    RowSignInvariant (weightedGramEvent w δ i k) := by
  intro s hs y
  have ha (a : I) : |s a| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
  have hh (j : J) : w j * (s i * y j i * (s k * y j k)) =
      s i * s k * (w j * (y j i * y j k)) := by ring
  simp only [weightedGramEvent, Set.mem_ofPred_eq, hh, ← Finset.mul_sum, mul_div_assoc,
    abs_mul, ha, one_mul]

variable [Fintype I] [DecidableEq I]

omit [Fintype J] in
theorem arrayFactor_diagonal (s : I → ℝ) (x : J × I → ℝ) :
    arrayFactor J (diagonal s) x = fun j i ↦ s i * x (j,i) := by
  funext j i
  simp [arrayFactor, mixRows, diagonal_apply]

omit [Fintype J] in
theorem arrayFactor_identity (x : J × I → ℝ) :
    arrayFactor J (1 : Matrix I I ℝ) x = fun j i ↦ x (j,i) := by
  funext j i
  simp [arrayFactor, mixRows, Matrix.one_apply]

theorem arrayScoreEntry_integrable (j : J) (i k : I) :
    Integrable (arrayScoreEntry j i k) (centeredArrayLaw J 1) := by
  have hl : (1 : Matrix I I ℝ) * (1 : Matrix I I ℝ)ᵀ = 1 := by simp
  rw [centeredArrayLaw_orthogonal J hl, integrable_map_measure
    (measurable_arrayScoreEntry j i k).aestronglyMeasurable
      (measurable_arrayFactor J 1).aemeasurable]
  have hx := diagonal_coordinate_moments (1 : J × I → ℝ) (j,i)
  have hy := diagonal_coordinate_moments (1 : J × I → ℝ) (j,k)
  simp only [Function.comp_def, arrayFactor_identity, arrayScoreEntry]
  exact (((hx.mul hy).sub (allMoments_const _)).integrable).div_const _

theorem RowSignInvariant.cross_integral (he : RowSignInvariant E) (hm : MeasurableSet E)
    (j : J) {i k : I} (hik : i ≠ k) :
    (∫ y in E, arrayScoreEntry j i k y ∂centeredArrayLaw J 1) = 0 := by
  let s := fun a : I ↦ if i = a then (-1 : ℝ) else 1
  have hs (a) : s a ^ 2 = 1 := by unfold s; split <;> norm_num
  have hd : diagonal s * (diagonal s)ᵀ = 1 := by
    rw [diagonal_transpose, diagonal_mul_diagonal]
    simp only [← sq, hs]
    exact diagonal_one
  have hl : (1 : Matrix I I ℝ) * (1 : Matrix I I ℝ)ᵀ = 1 := by simp
  have ht : arrayFactor J (diagonal s) ⁻¹' E = arrayFactor J 1 ⁻¹' E := by
    ext x
    rw [Set.mem_preimage, Set.mem_preimage, arrayFactor_diagonal, arrayFactor_identity]
    exact he s hs (fun j i ↦ x (j,i))
  have hx (x : J × I → ℝ) : arrayScoreEntry j i k (arrayFactor J (diagonal s) x) =
      -arrayScoreEntry j i k (arrayFactor J 1 x) := by
    rw [arrayFactor_diagonal, arrayFactor_identity]
    simp [s, arrayScoreEntry, hik, neg_div]
  have hh (L : Matrix I I ℝ) (hL : L * Lᵀ = 1) :
      (∫ y in E, arrayScoreEntry j i k y ∂centeredArrayLaw J 1) =
        ∫ x in arrayFactor J L ⁻¹' E, arrayScoreEntry j i k (arrayFactor J L x)
          ∂diagonalNormal 1 := by
    rw [centeredArrayLaw_orthogonal J hL, setIntegral_map hm
      (measurable_arrayScoreEntry j i k).aestronglyMeasurable
      (measurable_arrayFactor J L).aemeasurable]
  have h := hh _ hd
  simp_rw [ht, hx, integral_neg, ← hh _ hl] at h
  linarith

end ELU
