/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Projections.CenteredQuadratic
public import ELU.Algebra.TensorProducts.MatrixContraction

/-!
# Repeated copies of a matrix on a product index

Use the order copy, coordinate. In particular the block centering
projection removes the constant direction separately for every copy.
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I D : Type*} {n : ℕ}

noncomputable def arrayCopies (D : Type*) [DecidableEq D] (A : Matrix I I ℝ) :
    Matrix (D × I) (D × I) ℝ :=
  .of fun p q ↦ A p.2 q.2 * (1 : Matrix D D ℝ) p.1 q.1

variable [Fintype D] [DecidableEq D]

theorem arrayCopies_mulVec [Fintype I] (A : Matrix I I ℝ) (z : D × I → ℝ) (d : D) (i : I) :
    (arrayCopies D A *ᵥ z) (d, i) = (A *ᵥ (fun k ↦ z (d, k))) i := by
  simp [arrayCopies, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply,
    mul_ite, ite_mul]

theorem arrayCopies_quadratic [Fintype I] (A : Matrix I I ℝ) (z : D × I → ℝ) :
    z ⬝ᵥ (arrayCopies D A *ᵥ z) =
      ∑ d, (fun i ↦ z (d, i)) ⬝ᵥ (A *ᵥ (fun k ↦ z (d, k))) := by
  simp only [dotProduct, Fintype.sum_prod_type, arrayCopies_mulVec]

theorem arrayCopies_center (z : D × Fin n → ℝ) (d : D) (i : Fin n) :
    (arrayCopies D (centeringMatrix n) *ᵥ z) (d, i) = center (fun k ↦ z (d, k)) i := by
  rw [arrayCopies_mulVec, centering_mulVec]

theorem arrayCopies_center_sum (z : D × Fin n → ℝ) (d : D) :
    ∑ i, (arrayCopies D (centeringMatrix n) *ᵥ z) (d, i) = 0 := by
  simp only [arrayCopies_center, sum_center]

theorem arrayCopies_center_bound (D : Type*) [Fintype D] [DecidableEq D] (n : ℕ) :
    EuclideanBound (arrayCopies D (centeringMatrix n)) 1 := by
  intro z
  rw [one_pow, one_mul, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [arrayCopies_center]
  exact sum_le_sum fun d _ ↦ sum_sq_center_le (fun i ↦ z (d, i))

end ELU
