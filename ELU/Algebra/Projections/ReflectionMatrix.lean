/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reflection in the hyperplane perpendicular to a real vector

Use finite coordinate vectors with the Euclidean dot product. At zero
the matrix is the identity.
-/

@[expose] public section
open Matrix Finset
open scoped Matrix
namespace ELU

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def reflectionMatrix (w : I → ℝ) : Matrix I I ℝ :=
  1 - (2 / (w ⬝ᵥ w)) • vecMulVec w w

theorem reflectionMatrix_mulVec (w x : I → ℝ) :
    reflectionMatrix w *ᵥ x = x - (2 / (w ⬝ᵥ w) * (w ⬝ᵥ x)) • w := by
  rw [reflectionMatrix, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    show MulOpposite.op (w ⬝ᵥ x) • w i = w i * (w ⬝ᵥ x) from rfl]
  ring

theorem reflectionMatrix_transpose (w : I → ℝ) :
    (reflectionMatrix w)ᵀ = reflectionMatrix w := by
  rw [reflectionMatrix, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

theorem reflectionMatrix_sq (w : I → ℝ) : reflectionMatrix w * reflectionMatrix w = 1 := by
  by_cases hw : w = 0
  · simp [hw, reflectionMatrix]
  have hn : w ⬝ᵥ w ≠ 0 := mt dotProduct_self_eq_zero.mp hw
  rw [reflectionMatrix, sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc,
    mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The Euclidean squared norm is invariant. -/
theorem reflectionMatrix_norm (w x : I → ℝ) :
    (reflectionMatrix w *ᵥ x) ⬝ᵥ (reflectionMatrix w *ᵥ x) = x ⬝ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, reflectionMatrix_transpose,
    mulVec_mulVec, reflectionMatrix_sq, one_mulVec]

/-- The component along the normal changes sign. -/
theorem reflectionMatrix_dot (w x : I → ℝ) :
    w ⬝ᵥ (reflectionMatrix w *ᵥ x) = -(w ⬝ᵥ x) := by
  by_cases hw : w = 0
  · simp [hw]
  have hn : w ⬝ᵥ w ≠ 0 := mt dotProduct_self_eq_zero.mp hw
  rw [reflectionMatrix_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

/-- A symmetric matrix fixing the normal is preserved by reflection. -/
theorem reflectionMatrix_congruence {P : Matrix I I ℝ} (hs : Pᵀ = P)
    {w : I → ℝ} (hw : P *ᵥ w = w) :
    reflectionMatrix w * P * (reflectionMatrix w)ᵀ = P := by
  have he : w ᵥ* P = w := by rw [← mulVec_transpose, hs, hw]
  have hc : reflectionMatrix w * P = P * reflectionMatrix w := by
    rw [reflectionMatrix, sub_mul, one_mul, smul_mul_assoc, vecMulVec_mul, he,
      mul_sub, mul_one, mul_smul_comm, mul_vecMulVec, hw]
  rw [hc, reflectionMatrix_transpose, Matrix.mul_assoc, reflectionMatrix_sq, mul_one]

omit [DecidableEq I] in
/-- A normal in the projected space gives the same functional after projection. -/
theorem projected_dot_eq {P : Matrix I I ℝ} (hs : Pᵀ = P) {x : I → ℝ} (hx : P *ᵥ x = x)
    (v : I → ℝ) :
    (P *ᵥ v) ⬝ᵥ x = v ⬝ᵥ x := by
  have he := dotProduct_transpose_mulVec P v x
  rw [hs, hx, dotProduct_comm x] at he
  exact he.symm

end ELU
