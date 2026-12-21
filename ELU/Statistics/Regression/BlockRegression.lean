/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Comparison.BlockWhitening
import Mathlib.Analysis.Matrix.PosDef

/-!
# Removing a block of coordinates by population regression

The output has the original dimension. The selected rows vanish, so that a
common coordinate system can be used for different selections.
-/

@[expose] public section
open Matrix
open scoped Matrix
namespace ELU

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {A : Matrix I I ℝ}

/-- Matrix of regression coefficients on the selected variables. -/
noncomputable def blockPredictor (A : Matrix I I ℝ) (e : J ↪ I) : Matrix I J ℝ :=
  A * (rowSelection e)ᵀ * (A.submatrix e e)⁻¹

/-- Map from all variables to their population residuals. -/
noncomputable def residualMap (A : Matrix I I ℝ) (e : J ↪ I) : Matrix I I ℝ :=
  1 - blockPredictor A e * rowSelection e

theorem blockPredictor_selected (ha : A.PosDef) (e : J ↪ I) :
    rowSelection e * blockPredictor A e = 1 := by
  unfold blockPredictor
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, rowSelection_mul]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (ha.submatrix e.injective).isUnit)

theorem residualMap_selected (ha : A.PosDef) (e : J ↪ I) :
    rowSelection e * residualMap A e = 0 := by
  rw [residualMap, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    blockPredictor_selected ha, Matrix.one_mul, sub_self]

/-- Multivariate normal equations. -/
theorem residualMap_cross (ha : A.PosDef) (e : J ↪ I) :
    residualMap A e * A * (rowSelection e)ᵀ = 0 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (ha.submatrix e.injective).isUnit
  rw [residualMap, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul,
    Matrix.mul_assoc (blockPredictor A e), Matrix.mul_assoc (blockPredictor A e),
    rowSelection_mul, blockPredictor, Matrix.mul_assoc _ (A.submatrix e e)⁻¹,
    Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, sub_self]

/-- The covariance of the residual vector is the full Schur complement
with zeros in the selected rows and columns. -/
theorem residualMap_cov (ha : A.PosDef) (e : J ↪ I) :
    residualMap A e * A * (residualMap A e)ᵀ = residualMap A e * A := by
  conv_lhs => rhs; rw [residualMap, transpose_sub, transpose_one, transpose_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, residualMap_cross ha,
    Matrix.zero_mul, sub_zero]

omit [Fintype J] [DecidableEq J] in
theorem mul_rowSelection_transpose (B : Matrix I I ℝ) (f : J → I) (i : I) (j : J) :
    (B * (rowSelection f)ᵀ) i j = B i (f j) := by
  simp [Matrix.mul_apply, rowSelection, Matrix.one_apply]

/-- A larger set of regressors absorbs prior regression on a subset. -/
theorem residualMap_nested (ha : A.PosDef) (e : J ↪ I) (f : K ↪ I)
    (hf : ∀ k, ∃ j, e j = f k) : residualMap A e * residualMap A f = residualMap A e := by
  have hz : residualMap A e * A * (rowSelection f)ᵀ = 0 := by
    ext i k
    obtain ⟨j,hj⟩ := hf k
    rw [mul_rowSelection_transpose, ← hj, ← mul_rowSelection_transpose (residualMap A e * A) e i j,
      residualMap_cross ha, Matrix.zero_apply, Matrix.zero_apply]
  conv_lhs => rhs; rw [residualMap, blockPredictor]
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hz, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

end ELU
