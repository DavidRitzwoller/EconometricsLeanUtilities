/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianRotation
public import ELU.Algebra.Projections.ResidualCovariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral calculations for real covariance matrices

Express the trace and squared Frobenius norm in terms of the
eigenvalues, and transfer quadratic bounds to the eigenvalues and rows.
-/

@[expose] public section
open Matrix Finset Real
open scoped Matrix
namespace ELU

variable {J : Type*} [Fintype J] [DecidableEq J] {A : Matrix J J ℝ} {c C : ℝ}

/-- Eigenvalues satisfy the same bounds as the quadratic form on the unit sphere. -/
theorem eigenvalue_bounds (h : A.IsHermitian)
    (hl : ∀ x : J → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ k, x i * A i k * x k)
    (hu : ∀ x : J → ℝ, (∑ i, ∑ k, x i * A i k * x k) ≤ C * (∑ i, x i ^ 2))
    (j : J) : c ≤ h.eigenvalues j ∧ h.eigenvalues j ≤ C := by
  let v := h.eigenvectorBasis j
  have hv : ∑ i, v i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, h.eigenvectorBasis.orthonormal.1 j, one_pow]
  have he : h.eigenvalues j = ∑ i, ∑ k, v i * A i k * v k := by
    rw [h.eigenvalues_eq, real_quadratic_apply]
    rfl
  rw [he]
  simpa only [hv, mul_one] using And.intro (hl v) (hu v)

/-- Trace as a real sum, with no complex coercions. -/
theorem sum_eigenvalues (h : A.IsHermitian) : (∑ j, h.eigenvalues j) = ∑ j, A j j := by
  simpa [Matrix.trace] using h.trace_eq_sum_eigenvalues.symm

/-- A real symmetric matrix has squared Frobenius norm equal to the sum
of the squared eigenvalues, including multiplicities and zeros. -/
theorem sum_eigenvalues_sq (h : A.IsHermitian) :
    (∑ j, h.eigenvalues j ^ 2) = ∑ i, ∑ j, A i j ^ 2 := by
  obtain ⟨U, hu, hd⟩ := exists_orthogonal_diagonalization h
  calc
    _ = (diagonal h.eigenvalues * diagonal h.eigenvalues).trace := by
      rw [diagonal_mul_diagonal, trace_diagonal]
      simp [sq]
    _ = (A * A).trace := by
      rw [← hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (U * A) Uᵀ U,
        hu, Matrix.mul_one, trace_mul_cycle, ← Matrix.mul_assoc,
        hu, Matrix.one_mul]
    _ = _ := by
      refine sum_congr rfl fun i _ ↦ ?_
      change (A * A) i i = _
      rw [Matrix.mul_apply]
      refine sum_congr rfl fun j _ ↦ ?_
      have he : A j i = A i j := h.apply i j
      rw [he, sq]

/-- Orthogonal multiplication preserves the sum of squared entries. -/
theorem sum_sq_orthogonal_mulVec {U : Matrix J J ℝ} (hu : Uᵀ * U = 1) (x : J → ℝ) :
    (∑ i, (U *ᵥ x) i ^ 2) = ∑ i, x i ^ 2 := by
  simp only [sq]
  change (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ x
  rw [← dotProduct_transpose_mulVec U x (U *ᵥ x), mulVec_mulVec, hu, one_mulVec]

/-- Squared Euclidean operator bound from a bound on the spectrum. -/
theorem sum_sq_mulVec_le (h : A.IsHermitian) (hb : ∀ j, |h.eigenvalues j| ≤ C)
    (x : J → ℝ) : (∑ i, (A *ᵥ x) i ^ 2) ≤ C ^ 2 * (∑ i, x i ^ 2) := by
  obtain ⟨U, hu, hd⟩ := exists_orthogonal_diagonalization h
  have he : U * A = diagonal h.eigenvalues * U := by
    rw [← hd, Matrix.mul_assoc, hu, Matrix.mul_one]
  rw [← sum_sq_orthogonal_mulVec hu (A *ᵥ x), ← sum_sq_orthogonal_mulVec hu x,
    mulVec_mulVec, he, ← mulVec_mulVec, Finset.mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [mulVec_diagonal, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hb j).trans (le_abs_self _))) (sq_nonneg _)

/-- Every squared row length is at most the squared spectral bound. -/
theorem row_sum_sq_le (h : A.IsHermitian) (hb : ∀ j, |h.eigenvalues j| ≤ C)
    (i : J) : (∑ j, A i j ^ 2) ≤ C ^ 2 := by
  have he (j : J) : A.col i j = A i j := h.apply i j
  have hx : (∑ j, (Pi.single i (1 : ℝ) : J → ℝ) j ^ 2) = 1 := by
    simp [Pi.single_apply]
  simpa only [mulVec_single_one, he, hx, mul_one] using sum_sq_mulVec_le h hb (Pi.single i 1)

end ELU
