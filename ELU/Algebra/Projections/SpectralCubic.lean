/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Projections.CenteredQuadratic
import Mathlib.Tactic.Ring

/-!
# Coordinate bounds for a covariance-weighted vector

In a diagonal basis the new quadratic form has the cubes of the
eigenvalues as coefficients. Compare each cube to the eigenvalue
times the squared spectral bound.
-/

@[expose] public section
open Matrix Finset
open scoped Matrix
namespace ELU

variable {J : Type*} [Fintype J] [DecidableEq J] {A U : Matrix J J ℝ}
    {v : J → ℝ} {C : ℝ}

/-- Express a real quadratic form in an orthogonal diagonalizing basis. -/
theorem quadratic_in_eigenbasis (hu : Uᵀ * U = 1) (hd : U * A * Uᵀ = diagonal v)
    (x : J → ℝ) :
    (∑ i, ∑ j, x i * A i j * x j) = ∑ i, v i * (U *ᵥ x) i ^ 2 := by
  have he : A = Uᵀ * diagonal v * (Uᵀ)ᵀ := by
    rw [transpose_transpose, ← hd, Matrix.mul_assoc Uᵀ, Matrix.mul_assoc (U * A),
      hu, Matrix.mul_one, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  conv_lhs => rw [he, congruence_quadratic, transpose_transpose]
  simp only [diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq,
    mem_univ, ite_true]
  exact sum_congr rfl fun i _ ↦ by ring

/-- Upper bound for the original quadratic form evaluated at the
matrix-vector product. -/
theorem quadratic_mulVec_le (ha : A.PosSemidef) (hb : ∀ j, ha.1.eigenvalues j ≤ C)
    (x : J → ℝ) :
    (∑ i, ∑ j, (A *ᵥ x) i * A i j * (A *ᵥ x) j) ≤
      C ^ 2 * (∑ i, ∑ j, x i * A i j * x j) := by
  obtain ⟨U, hu, hd⟩ := exists_orthogonal_diagonalization ha.1
  have he : U * A = diagonal ha.1.eigenvalues * U := by
    rw [← hd, Matrix.mul_assoc, hu, Matrix.mul_one]
  rw [quadratic_in_eigenbasis hu hd, quadratic_in_eigenbasis hu hd, Finset.mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [mulVec_mulVec, he, ← mulVec_mulVec, mulVec_diagonal, mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (ha.eigenvalues_nonneg j) (hb j) 2)
    (mul_nonneg (ha.eigenvalues_nonneg j) (sq_nonneg _))

/-- The diagonal of the covariance of A times a centered vector with
covariance A is bounded by the squared spectral bound times the old diagonal. -/
theorem cubic_diagonal_le (ha : A.PosSemidef) (hb : ∀ j, ha.1.eigenvalues j ≤ C) (i : J) :
    (A * A * Aᵀ) i i ≤ C ^ 2 * A i i := by
  have he (j : J) : A.col i j = A i j := ha.1.apply i j
  have ht := quadratic_mulVec_le ha hb (Pi.single i 1)
  rw [congruence_apply]
  simp only [mulVec_single_one, he] at ht
  simpa [Pi.single_apply, ite_mul, mul_ite] using ht

end ELU
