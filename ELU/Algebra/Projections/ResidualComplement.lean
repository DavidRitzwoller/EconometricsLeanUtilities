/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Regression.ResidualProjection
public import ELU.Algebra.Projections.FrobeniusProjection
import Mathlib.Tactic.FieldSimp

/-!
# The two directions removed by regression with an intercept
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {n : ℕ} {x : Fin n → ℝ}

/-- The complement of the residual map for a centered regressor. -/
noncomputable def residualComplement (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.of (residualWeight x)

theorem residualComplement_apply (x : Fin n → ℝ) (i j : Fin n) :
    residualComplement x i j = 1 / (n : ℝ) + x i * x j / ∑ k, x k ^ 2 := by
  simp only [residualComplement, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
    residualWeight, centerWeight]
  ring

theorem residualComplement_transpose (x : Fin n → ℝ) :
    (residualComplement x)ᵀ = residualComplement x := by
  ext i j
  rw [transpose_apply, residualComplement_apply, residualComplement_apply, mul_comm (x j)]

theorem residualComplement_sq (hx : ∑ i, x i = 0) (hv : 0 < ∑ i, x i ^ 2) :
    residualComplement x * residualComplement x = residualComplement x := by
  have hu (i : Fin n) : ∑ j, residualComplement x i j = 1 := by
    simp only [residualComplement, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_residualWeight x hx, sub_zero]
  have hw (i : Fin n) : ∑ j, residualComplement x i j * x j = x i := by
    simp only [residualComplement, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true,
      sum_residualWeight_regressor x hx hv, sub_zero]
  ext i j
  rw [Matrix.mul_apply, residualComplement_apply x i j]
  simp_rw [fun k ↦ residualComplement_apply x k j, mul_add,
    ← mul_div_assoc, ← mul_assoc, sum_add_distrib, ← sum_div, ← sum_mul, hu, hw, one_mul]

theorem residualComplement_bound (hx : ∑ i, x i = 0) (hv : 0 < ∑ i, x i ^ 2) :
    EuclideanBound (residualComplement x) 1 :=
  euclideanBound_of_projection (residualComplement_transpose x) (residualComplement_sq hx hv)

/-- The sum of the squared row lengths equals the trace, here exactly two. -/
theorem residualComplement_sum_sq (hn : 0 < n) (hx : ∑ i, x i = 0)
    (hv : 0 < ∑ i, x i ^ 2) :
    ∑ i, ∑ j, residualComplement x i j ^ 2 = 2 := by
  have he (i : Fin n) : ∑ j, residualComplement x i j ^ 2 = residualComplement x i i := by
    have ht : residualComplement x * (residualComplement x)ᵀ = residualComplement x := by
      rw [residualComplement_transpose, residualComplement_sq hx hv]
    calc
      _ = (residualComplement x * (residualComplement x)ᵀ) i i := by
        rw [Matrix.mul_apply]
        simp only [transpose_apply, sq]
      _ = _ := by rw [ht]
  rw [sum_congr rfl (fun i _ ↦ he i)]
  simp only [residualComplement_apply, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← sum_div, ← sq, div_self hv.ne']
  rw [mul_one_div, div_self (by positivity : (n : ℝ) ≠ 0)]
  norm_num

end ELU
