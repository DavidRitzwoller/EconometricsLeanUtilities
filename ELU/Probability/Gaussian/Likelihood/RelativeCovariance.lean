/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Matrices.FrobeniusCongruence
public import ELU.Algebra.Projections.ProjectedSquareRoot
import Mathlib.Analysis.Matrix.PosDef

/-!
# Simultaneous diagonal coordinates for two positive covariances
-/

@[expose] public section
open Matrix Finset Real
open scoped Matrix
namespace ELU

variable {I : Type*} [Fintype I] [DecidableEq I] {A C : Matrix I I ℝ} {c : ℝ}

/-- Factor a positive covariance and bound the action of the inverse root. -/
theorem covariance_root_pair (ha : A.PosDef)
    (hl : ∀ x : I → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * A i j * x j) :
    ∃ R S : Matrix I I ℝ, Rᵀ = R ∧ Sᵀ = S ∧ R * R = A ∧ R * S = 1 ∧ S * R = 1 ∧
      ∀ x : I → ℝ, c * (∑ i, (S *ᵥ x) i ^ 2) ≤ ∑ i, x i ^ 2 := by
  obtain ⟨R,_,hr,he,_⟩ := exists_projected_sqrt ha.posSemidef (Matrix.mul_one A)
  have hd := (Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit
  rw [← he, det_mul] at hd
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr fun h ↦ hd.ne_zero (by rw [h, zero_mul])
  have hrs := Matrix.mul_nonsing_inv R hu
  refine ⟨R, R⁻¹, hr, by rw [transpose_nonsing_inv, hr], he,
    hrs, Matrix.nonsing_inv_mul R hu, fun x ↦ ?_⟩
  apply (hl (R⁻¹ *ᵥ x)).trans
  rw [← real_quadratic_apply, star_trivial, ← he, ← symmetric_mulVec_sq hr,
    mulVec_mulVec, hrs, one_mulVec]
  simp only [dotProduct, sq, le_refl]

/-- Whiten the first covariance and diagonalize the second. The columns
of L map independent coordinates back to the original coordinates. -/
theorem relative_covariance_factors (ha : A.PosDef) (hb : C.PosDef) (hc : 0 ≤ c)
    (hl : ∀ x : I → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * A i j * x j) :
    ∃ (L : Matrix I I ℝ) (u : I → ℝ), (∀ i, 0 < u i) ∧ L * Lᵀ = A ∧
      L * diagonal u * Lᵀ = C ∧
      c ^ 2 * (∑ i, (u i - 1) ^ 2) ≤ ∑ i, ∑ j, ((C - A) i j) ^ 2 := by
  obtain ⟨R,S,hr,hs,he,hrs,hsr,hl'⟩ := covariance_root_pair ha hl
  have hi : Function.Injective S.mulVec := by
    intro x y hxy
    have h := congrArg R.mulVec hxy
    simpa only [mulVec_mulVec, hrs, one_mulVec] using h
  have hd : (S * C * Sᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hs] using
      hb.conjTranspose_mul_mul_same hi
  obtain ⟨U,hu,hdg⟩ := exists_orthogonal_diagonalization hd.1
  refine ⟨R * Uᵀ, hd.1.eigenvalues, hd.eigenvalues_pos, ?_, ?_, ?_⟩
  · rw [transpose_mul, transpose_transpose, hr, ← Matrix.mul_assoc,
      Matrix.mul_assoc R Uᵀ U, hu, Matrix.mul_one, he]
  · have hru : R * Uᵀ * U = R := by rw [Matrix.mul_assoc, hu, Matrix.mul_one]
    rw [← hdg, transpose_mul R Uᵀ, transpose_transpose, hr]
    simp only [← Matrix.mul_assoc, hru, hrs, Matrix.one_mul]
    rw [Matrix.mul_assoc _ Uᵀ U, hu, Matrix.mul_one, hs, Matrix.mul_assoc, hsr,
      Matrix.mul_one]
  · have hw : S * A * Sᵀ = 1 := by
      rw [← he, ← Matrix.mul_assoc, hsr, Matrix.one_mul, hs, hrs]
    rw [sum_sq_eigenvalues_sub_one hd.1, ← hw, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact sum_sq_congruence_scaled hc hl' (C - A)

end ELU
