/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianCentering
public import ELU.Algebra.Matrices.SpectralBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centering and row-sum bounds on quadratic forms

A common absolute row-sum bound for a symmetric matrix bounds the
absolute quadratic form on the unit sphere. A congruence by the
centering projection preserves this bound.
-/

@[expose] public section
open Matrix Finset
open scoped Matrix
namespace ELU

variable {n : ℕ} {I J : Type*} [Fintype I] [Fintype J] {C : ℝ}

/-- The two terms from twice the product bound contribute equally by
symmetry of the coefficient matrix. -/
theorem abs_quadratic_le_of_rows {A : Matrix I I ℝ} (h : A.IsHermitian)
    (hb : ∀ i, (∑ j, |A i j|) ≤ C) (x : I → ℝ) :
    |∑ i, ∑ j, x i * A i j * x j| ≤ C * (∑ i, x i ^ 2) := by
  have he (i j : I) :
      |x i * A i j * x j| ≤ (|A i j| * x i ^ 2 + |A j i| * x j ^ 2) / 2 := by
    have hs : A j i = A i j := h.apply i j
    rw [hs, abs_mul, abs_mul]
    have ht : 2 * |x i| * |x j| ≤ x i ^ 2 + x j ^ 2 := by
      nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
    linarith [mul_le_mul_of_nonneg_left ht (abs_nonneg (A i j))]
  have hu : (∑ i, ∑ j, |A i j| * x i ^ 2) ≤ C * (∑ i, x i ^ 2) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, ∑ j, (|A i j| * x i ^ 2 + |A j i| * x j ^ 2) / 2 :=
      sum_le_sum fun i _ ↦ (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ he i j)
    _ ≤ _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [sum_comm (f := fun i j ↦ |A j i| * x j ^ 2)]
      linarith

/-- Centering removes the squared length of the projection onto constants. -/
theorem sum_sq_center_le (x : Fin n → ℝ) : (∑ i, center x i ^ 2) ≤ ∑ i, x i ^ 2 := by
  have he (i : Fin n) : x i ^ 2 =
      center x i ^ 2 + 2 * sampleMean x * center x i + sampleMean x ^ 2 := by
    unfold center
    ring
  conv_rhs => arg 2; ext i; rw [he i]
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_center, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Symmetry of the matrix subtracting the arithmetic mean. -/
theorem centering_transpose (n : ℕ) : (centeringMatrix n)ᵀ = centeringMatrix n := by
  ext i j
  simp [centeringMatrix, centerWeight, eq_comm]

/-- Matrix action of empirical centering. -/
theorem centering_mulVec (x : Fin n → ℝ) : centeringMatrix n *ᵥ x = center x :=
  funext fun i ↦ sum_centerWeight_mul x i

/-- The centering matrix is an orthogonal projection. -/
theorem centering_mul_self (n : ℕ) : centeringMatrix n * centeringMatrix n = centeringMatrix n := by
  rw [ext_iff_mulVec]
  intro x
  rw [← mulVec_mulVec, centering_mulVec, centering_mulVec, center_idempotent]

/-- The quadratic form of a real covariance congruence at x is the original
quadratic form evaluated at the transpose times x. -/
theorem congruence_quadratic (L : Matrix J I ℝ) (A : Matrix I I ℝ) (x : J → ℝ) :
    (∑ i, ∑ j, x i * (L * A * Lᵀ) i j * x j) =
      ∑ i, ∑ j, (Lᵀ *ᵥ x) i * A i j * (Lᵀ *ᵥ x) j := by
  rw [← real_quadratic_apply, ← real_quadratic_apply, ← mulVec_mulVec, ← mulVec_mulVec]
  simp only [star_trivial, dotProduct_mulVec x L, mulVec_transpose]

/-- The centering projection cannot increase the quadratic bound. -/
theorem centered_quadratic_le {A : Matrix (Fin n) (Fin n) ℝ} (hc : 0 ≤ C)
    (hu : ∀ x : Fin n → ℝ, (∑ i, ∑ j, x i * A i j * x j) ≤ C * (∑ i, x i ^ 2))
    (x : Fin n → ℝ) :
    (∑ i, ∑ j, x i * (centeringMatrix n * A * (centeringMatrix n)ᵀ) i j * x j) ≤
      C * (∑ i, x i ^ 2) := by
  rw [congruence_quadratic, centering_transpose, centering_mulVec]
  exact (hu _).trans (mul_le_mul_of_nonneg_left (sum_sq_center_le x) hc)

end ELU
