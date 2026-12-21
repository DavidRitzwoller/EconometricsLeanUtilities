/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Matrices.SpectralBounds
import Mathlib.Tactic.Ring

/-!
# Frobenius bounds for congruences and shifted eigenvalues
-/

@[expose] public section
open Matrix Finset
open scoped Matrix
namespace ELU

variable {I : Type*} [Fintype I] {S : Matrix I I ℝ} {c : ℝ}

/-- Sum the vector bound over the columns. -/
theorem sum_sq_left_mul_scaled
    (hs : ∀ x : I → ℝ, c * (∑ i, (S *ᵥ x) i ^ 2) ≤ ∑ i, x i ^ 2)
    (E : Matrix I I ℝ) :
    c * (∑ i, ∑ j, (S * E) i j ^ 2) ≤ ∑ i, ∑ j, E i j ^ 2 := by
  rw [sum_comm, mul_sum, sum_comm (f := fun i j ↦ E i j ^ 2)]
  exact sum_le_sum fun j _ ↦ hs (E.col j)

/-- The same bound for right multiplication by the transpose. -/
theorem sum_sq_right_mul_scaled
    (hs : ∀ x : I → ℝ, c * (∑ i, (S *ᵥ x) i ^ 2) ≤ ∑ i, x i ^ 2)
    (E : Matrix I I ℝ) :
    c * (∑ i, ∑ j, (E * Sᵀ) i j ^ 2) ≤ ∑ i, ∑ j, E i j ^ 2 := by
  have h := sum_sq_left_mul_scaled hs Eᵀ
  rw [← transpose_transpose S, ← transpose_mul] at h
  simp only [transpose_apply] at h
  rw [sum_comm, sum_comm (f := fun i j ↦ E i j ^ 2)]
  exact h

theorem sum_sq_congruence_scaled (hc : 0 ≤ c)
    (hs : ∀ x : I → ℝ, c * (∑ i, (S *ᵥ x) i ^ 2) ≤ ∑ i, x i ^ 2)
    (E : Matrix I I ℝ) :
    c ^ 2 * (∑ i, ∑ j, (S * E * Sᵀ) i j ^ 2) ≤ ∑ i, ∑ j, E i j ^ 2 := by
  rw [sq c, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (sum_sq_right_mul_scaled hs (S * E)) hc).trans
    (sum_sq_left_mul_scaled hs E)

/-- The identity is the reference point for relative perturbations. -/
theorem sum_sq_eigenvalues_sub_one [DecidableEq I] (hs : S.IsHermitian) :
    (∑ i, (hs.eigenvalues i - 1) ^ 2) = ∑ i, ∑ j, ((S - 1) i j) ^ 2 := by
  have h (i : I) : (∑ j, ((S - 1) i j) ^ 2) =
      (∑ j, S i j ^ 2) - 2 * S i i + 1 := by
    simp only [Matrix.sub_apply, Matrix.one_apply, sub_sq, mul_ite, mul_one,
      mul_zero, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), sum_add_distrib,
      sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
  simp_rw [h, sub_sq, mul_one, one_pow]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_eigenvalues_sq hs,
    sum_eigenvalues hs, sum_add_distrib, sum_sub_distrib, ← mul_sum]

end ELU
