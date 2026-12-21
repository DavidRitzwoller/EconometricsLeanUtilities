/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Matrices.FrobeniusCongruence
public import ELU.Algebra.TensorProducts.MatrixContraction
public import ELU.Algebra.Projections.ProjectedSquareRoot
import Mathlib.Tactic.Linarith

/-!
# Frobenius bounds after removing directions on both sides
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I K : Type*} [Fintype I] {A D : Matrix I I ℝ} {r : ℝ}

theorem mul_row_sq_eq_congruence (D : Matrix K I ℝ) (ha : Aᵀ = A) (i : K) :
    (∑ k, (D * A) i k ^ 2) = (D * (A * A) * Dᵀ) i i := by
  have he : D * (A * A) * Dᵀ = (D * A) * (D * A)ᵀ := by
    rw [transpose_mul, ha, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [he, Matrix.mul_apply]
  simp only [transpose_apply, sq]

/-- The bound applies to each row separately, including a zero row. -/
theorem EuclideanBound.congruence_row (h : EuclideanBound A r) (hr : 0 ≤ r)
    (D : Matrix K I ℝ) (i : K) :
    (D * A * Dᵀ) i i ≤ r * ∑ k, D i k ^ 2 := by
  have he : (D * A * Dᵀ) i i = D i ⬝ᵥ (A *ᵥ D i) := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec]
  rw [he]
  refine le_of_sq_le_sq ((h.dot_sq (D i) (D i)).trans_eq ?_) (by positivity)
  ring

theorem euclideanBound_of_projection (hs : Dᵀ = D) (hd : D * D = D) :
    EuclideanBound D 1 := by
  intro x
  have he := symmetric_mulVec_sq hs x
  rw [hd] at he
  have hn := sum_nonneg (s := univ) (fun i _ ↦ sq_nonneg (x i - (D *ᵥ x) i))
  simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum] at hn
  simp only [dotProduct, ← sq] at he
  rw [one_pow, one_mul]
  linarith only [hn, he]

/-- Expand the congruence around the identity. The three resulting terms
have Frobenius norm at most that of the one-sided change. -/
theorem sum_sq_congruence_sub [DecidableEq I] (ha : Aᵀ = A) (hd : EuclideanBound D 1) :
    (∑ i, ∑ j, ((((1 : Matrix I I ℝ) - D) * A * ((1 : Matrix I I ℝ) - D)ᵀ) i j - A i j) ^ 2) ≤
      9 * ∑ i, ∑ j, (D * A) i j ^ 2 := by
  have h0 (x : I → ℝ) : 1 * (∑ i, (D *ᵥ x) i ^ 2) ≤ ∑ i, x i ^ 2 := by
    simpa using hd x
  have hc := sum_sq_right_mul_scaled h0 (D * A)
  rw [one_mul] at hc
  have ht : (∑ i, ∑ j, (A * Dᵀ) i j ^ 2) = ∑ i, ∑ j, (D * A) i j ^ 2 := by
    rw [show A * Dᵀ = (D * A)ᵀ by rw [transpose_mul, ha], sum_comm]
    rfl
  have he (i j : I) :
      ((((1 : Matrix I I ℝ) - D) * A * ((1 : Matrix I I ℝ) - D)ᵀ) i j - A i j) ^ 2 ≤
      3 * ((D * A) i j ^ 2 + (A * Dᵀ) i j ^ 2 + (D * A * Dᵀ) i j ^ 2) := by
    simp only [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
    linarith only [sq_nonneg ((D * A) i j - (A * Dᵀ) i j),
      sq_nonneg ((D * A) i j + (D * A * Dᵀ) i j),
      sq_nonneg ((A * Dᵀ) i j + (D * A * Dᵀ) i j)]
  refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ he i j).trans ?_
  simp only [← mul_sum, sum_add_distrib, ht]
  linarith only [hc]

end ELU
