/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.TensorProducts.MatrixContraction
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Independent repetition of a matrix on each column
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I J K D : Type*} [DecidableEq D]

/-- The block diagonal matrix with one copy of A per column. -/
noncomputable def repeatMatrix (D : Type*) [DecidableEq D] (A : Matrix I J ℝ) :
    Matrix (D × I) (D × J) ℝ := Matrix.of fun p q ↦ A p.2 q.2 * (1 : Matrix D D ℝ) p.1 q.1

theorem repeatMatrix_one (D : Type*) [DecidableEq D] (I : Type*) [DecidableEq I] :
    repeatMatrix D (1 : Matrix I I ℝ) = 1 := by
  ext ⟨j,i⟩ ⟨l,k⟩
  by_cases hj : j = l <;> by_cases hi : i = k <;>
    simp [repeatMatrix, Matrix.one_apply, hj, hi]

theorem repeatMatrix_transpose (D : Type*) [DecidableEq D] (A : Matrix I J ℝ) :
    (repeatMatrix D A)ᵀ = repeatMatrix D Aᵀ := by
  ext ⟨j,i⟩ ⟨l,k⟩
  simp only [transpose_apply, repeatMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases h : j = l <;> simp [h, Ne.symm]

variable [Fintype D] [Fintype J]

theorem repeatMatrix_mulVec (A : Matrix I J ℝ) (x : D × J → ℝ) (d : D) (i : I) :
    (repeatMatrix D A *ᵥ x) (d,i) = (A *ᵥ fun j ↦ x (d,j)) i := by
  simp only [mulVec, dotProduct, repeatMatrix, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single d]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem repeatMatrix_mul (D : Type*) [Fintype D] [DecidableEq D]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    repeatMatrix D A * repeatMatrix D B = repeatMatrix D (A * B) := by
  ext ⟨d,i⟩ ⟨e,k⟩
  change (repeatMatrix D A *ᵥ fun p ↦ repeatMatrix D B p (e,k)) (d,i) = _
  rw [repeatMatrix_mulVec]
  simp only [repeatMatrix, Matrix.of_apply, mulVec, dotProduct, Matrix.mul_apply,
    Finset.sum_mul, mul_assoc]

theorem EuclideanBound.repeat [Fintype I] {A : Matrix I J ℝ} {r : ℝ}
    (h : EuclideanBound A r) (D : Type*) [Fintype D] [DecidableEq D] :
    EuclideanBound (repeatMatrix D A) r := by
  intro x
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  simp only [repeatMatrix_mulVec]
  exact sum_le_sum fun d _ ↦ h (fun j ↦ x (d,j))

end ELU
