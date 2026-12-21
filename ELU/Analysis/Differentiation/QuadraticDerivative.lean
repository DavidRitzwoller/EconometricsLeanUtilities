/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-!
# Coordinate derivatives of a symmetric quadratic form
-/

@[expose] public section
open Matrix
open scoped Matrix
namespace ELU

variable {I : Type*} [Fintype I] [DecidableEq I] {P : Matrix I I ℝ}

/-- Differentiate one entry in a matrix-vector product. -/
theorem hasDerivAt_mulVec_coordinate (P : Matrix I I ℝ) (v : I → ℝ) (i j : I) :
    HasDerivAt (fun t : ℝ ↦ (P *ᵥ (v + t • Pi.single i 1)) j) (P j i) 0 := by
  simp only [mulVec_add, mulVec_smul, mulVec_single_one, Pi.add_apply, Pi.smul_apply,
    Matrix.col_apply, smul_eq_mul]
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (P j i)).const_add ((P *ᵥ v) j)

/-- The gradient of a real symmetric quadratic form in one coordinate. -/
theorem hasDerivAt_quadratic_coordinate (hs : Pᵀ = P) (v : I → ℝ) (i : I) :
    HasDerivAt (fun t : ℝ ↦ (v + t • Pi.single i 1) ⬝ᵥ (P *ᵥ (v + t • Pi.single i 1)))
      (2 * (P *ᵥ v) i) 0 := by
  have h0 := hasDerivAt_id' (0 : ℝ)
  have hd := ((h0.mul_const ((P *ᵥ v) i)).const_add (v ⬝ᵥ (P *ᵥ v))).add
    (h0.mul (hasDerivAt_mulVec_coordinate P v i i))
  have he : v ⬝ᵥ (P *ᵥ Pi.single i 1) = (P *ᵥ v) i := by
    have h := dotProduct_transpose_mulVec P v (Pi.single i 1)
    rwa [hs, single_dotProduct, one_mul] at h
  convert hd using 1
  · funext t
    rw [add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul, one_mul,
      mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, he]
    simp only [Pi.add_apply, Pi.mul_apply, mulVec_add, mulVec_smul]
  · simp [two_mul]

end ELU
