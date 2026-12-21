/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-!
# Square root of a covariance supported on a subspace

A right identity for a positive semidefinite matrix is a right
identity for its symmetric positive semidefinite square root.
-/

@[expose] public section
open Matrix
open scoped Matrix MatrixOrder
namespace ELU

variable {I : Type*} [Fintype I] {A B P : Matrix I I ℝ}

/-- Squared Euclidean length after multiplication by a symmetric matrix. -/
theorem symmetric_mulVec_sq (hs : Bᵀ = B) (x : I → ℝ) :
    (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ ((B * B) *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, mulVec_mulVec, dotProduct_comm]

/-- Matrices annihilated by the covariance are annihilated by its
square root. Here the matrix in the kernel is P minus the identity. -/
theorem exists_projected_sqrt (ha : A.PosSemidef) (hap : A * P = A) :
    ∃ B : Matrix I I ℝ, B.PosSemidef ∧ Bᵀ = B ∧ B * B = A ∧ B * P = B := by
  classical
  let B := CFC.sqrt A
  have hb : B.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hs : Bᵀ = B := by simpa [IsHermitian] using hb.isHermitian
  have he : B * B = A := CFC.sqrt_mul_sqrt_self A ha.nonneg
  refine ⟨B, hb, hs, he, ?_⟩
  have hz (x : I → ℝ) : B *ᵥ (P *ᵥ x - x) = 0 := by
    apply dotProduct_self_eq_zero.mp
    rw [symmetric_mulVec_sq hs, he, mulVec_sub, mulVec_mulVec, hap, sub_self, dotProduct_zero]
  ext i j
  have h := hz (Pi.single j 1)
  rw [mulVec_sub, mulVec_mulVec, sub_eq_zero, mulVec_single_one, mulVec_single_one] at h
  exact congrFun h i

end ELU
