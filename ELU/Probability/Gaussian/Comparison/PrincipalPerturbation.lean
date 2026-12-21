/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Projections.ResidualCovariance
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative positivity on principal submatrices
-/

@[expose] public section
open Matrix Finset Real
open scoped Matrix
namespace ELU

variable {I J : Type*} [Fintype I] {A B : Matrix I I ℝ} {c e : ℝ}

/-- Lower spectral bounds pass to every principal submatrix. -/
theorem principal_quadratic_lower [Fintype J] (ha : A.IsHermitian)
    (hl : ∀ x : I → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * A i j * x j)
    {f : J → I} (hf : Function.Injective f) (x : J → ℝ) :
    c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * (A.submatrix f f) i j * x j := by
  classical
  have hd : (A - diagonal fun _ ↦ c).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (ha.sub (isHermitian_diagonal _)) ?_
    intro y
    rw [sub_mulVec, dotProduct_sub, real_quadratic_apply, sub_nonneg]
    refine le_trans (le_of_eq ?_) (hl y)
    simp only [dotProduct, Pi.star_apply, star_trivial, mulVec_diagonal, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  have hb := (hd.submatrix f).dotProduct_mulVec_nonneg x
  rw [submatrix_sub, Pi.sub_apply, Pi.sub_apply, submatrix_diagonal _ f hf,
    sub_mulVec, dotProduct_sub,
    real_quadratic_apply, sub_nonneg] at hb
  refine le_trans (le_of_eq ?_) hb
  simp only [dotProduct, Pi.star_apply, star_trivial, mulVec_diagonal, mul_sum, Function.comp_apply]
  exact sum_congr rfl fun i _ ↦ by ring

/-- An entrywise error of e costs at most dimension times e in the
quadratic lower bound. -/
theorem quadratic_lower_perturbation
    (hl : ∀ x : I → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * A i j * x j)
    (he : 0 ≤ e) (hd : ∀ i j, |B i j - A i j| ≤ e) (x : I → ℝ) :
    (c - Fintype.card I * e) * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * B i j * x j := by
  have hb : ∀ i j, x i * A i j * x j - x i * B i j * x j ≤ e * |x i| * |x j| := by
    intro i j
    rw [← mul_sub_right_distrib, ← mul_sub, mul_comm e]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd i j)
      (abs_nonneg _)) (abs_nonneg _)
  have h := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦ hb i j
  have h' := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i ↦ |x i|)
  simp only [card_univ, sq_abs] at h'
  have hh : (∑ i, ∑ j, e * |x i| * |x j|) = e * (∑ i, |x i|) ^ 2 := by
    simp only [sq, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  rw [hh] at h
  simp only [sum_sub_distrib] at h
  linarith only [hl x, h, mul_le_mul_of_nonneg_left h' he]

/-- Frobenius norm from a common entrywise bound. -/
theorem frobenius_of_entry_bound (he : 0 ≤ e) (hd : ∀ i j, |B i j - A i j| ≤ e) :
    √(∑ i, ∑ j, ((B - A) i j) ^ 2) ≤ (Fintype.card I : ℝ) * e := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _i : I, ∑ _j : I, e ^ 2 :=
      sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ sq_le_sq.mpr
        ((hd i j).trans (le_abs_self e))
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

end ELU
