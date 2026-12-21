/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.CharacteristicFunctions.ArrayTransformTaylor
import Mathlib.Tactic.Ring

/-!
# Sign conjugation preserves covariance neighborhoods
-/

@[expose] public section
open Matrix
namespace ELU

variable {I : Type*} {s : I → ℝ} {A B : Matrix I I ℝ} {r : ℝ}

/-- Conjugation by the diagonal matrix of row signs. -/
noncomputable def signCov (s : I → ℝ) : Matrix I I ℝ →ₗ[ℝ] Matrix I I ℝ where
  toFun S := Matrix.of fun i j ↦ s i * S i j * s j
  map_add' S T := by ext; simp [mul_add, add_mul]
  map_smul' a S := by ext; simp; ring

theorem signCov_apply (s : I → ℝ) (A : Matrix I I ℝ) (i j : I) :
    signCov s A i j = s i * A i j * s j := rfl

theorem signCov_eq [Fintype I] [DecidableEq I] (s : I → ℝ) (A : Matrix I I ℝ) :
    signCov s A = diagonal s * A * (diagonal s)ᵀ := by
  ext i j
  rw [signCov_apply, diagonal_transpose, mul_diagonal, diagonal_mul]

theorem signCov_psd [Finite I] (s : I → ℝ) (ha : A.PosSemidef) : (signCov s A).PosSemidef := by
  classical
  let := Fintype.ofFinite I
  rw [signCov_eq, ← conjTranspose_eq_transpose_of_trivial]
  exact ha.mul_mul_conjTranspose_same _

theorem abs_signCov_sub (hs : ∀ i, s i ^ 2 = 1) (A B : Matrix I I ℝ) (i j : I) :
    |signCov s A i j - signCov s B i j| = |A i j - B i j| := by
  have h (k) : |s k| = 1 := by rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
  rw [← Matrix.sub_apply, ← map_sub, signCov_apply, Matrix.sub_apply, abs_mul, abs_mul,
    h, h, one_mul, mul_one]

theorem InCovBall.sign [Finite I] (h : InCovBall B r A) (hs : ∀ i, s i ^ 2 = 1)
    (hb : signCov s B = B) : InCovBall B r (signCov s A) := by
  refine ⟨signCov_psd s h.1, fun i j ↦ ?_⟩
  exact ((congrArg (fun M : Matrix I I ℝ ↦ |signCov s A i j - M i j|) hb.symm).trans
    (abs_signCov_sub hs _ _ _ _)).trans_le (h.2 i j)

end ELU
