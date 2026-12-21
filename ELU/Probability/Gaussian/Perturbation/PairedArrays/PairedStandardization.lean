/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedCovariance
public import ELU.Probability.Gaussian.Comparison.GaussianRowEvents
public import ELU.Probability.Gaussian.Arrays.GaussianPrincipalLaw
public import ELU.Probability.Gaussian.Comparison.GaussianEventTransfer
import Mathlib.Tactic.FieldSimp

/-!
# Fixed marginal coordinates for a family of paired Gaussian arrays
-/

@[expose] public section
open MeasureTheory Matrix Real
open scoped Matrix
namespace ELU

variable {I J D Ω : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
  {A : Matrix I I ℝ} {B : Matrix J J ℝ} {R : Matrix I J ℝ} {c t : ℝ}
  {μ : Measure Ω} {X : Ω → D → I ⊕ J → ℝ}

theorem Whitening.restoreLaw (D : Type*) [Fintype D] (P : Whitening A c) (ha : A.PosSemidef) :
    MeasurePreserving (restoreRows P.factor) (whiteGaussian (D × I)) (centeredArrayLaw D A) := by
  classical
  refine ⟨measurable_restoreRows _, ?_⟩
  have hh := (gaussianArray_sample D ha).factor_law (L := P.factor)
    (u := 1) (fun _ ↦ zero_le_one) (by rw [diagonal_one', Matrix.mul_one, P.factor_cov])
  change (whiteGaussian (D × I)).map (arrayFactor D P.factor) = _
  have he : whiteGaussian (D × I) = diagonalNormal (fun _ : D × I ↦ 1) := by
    simp [whiteGaussian, diagonalNormal, zeroNormal]
  rw [he]
  exact hh.symm

theorem GaussianArray.pairedCoupling (hx : GaussianArray μ X (pairedCov A B R) 1)
    (hm : Measurable X) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (P : Whitening A c) (Q : Whitening B c) :
    StandardCoupling μ
      (fun ω ↦ rowVector (P.white * rowSelection Sum.inl) (X ω))
      (fun ω ↦ rowVector (Q.white * rowSelection Sum.inr) (X ω))
      (standardCross D P Q R) := by
  have hp : P.white * (pairedCov A B R).submatrix Sum.inl Sum.inl * P.whiteᵀ = 1 := P.whiten
  have hq : Q.white * (pairedCov A B R).submatrix Sum.inr Sum.inr * Q.whiteᵀ = 1 := Q.whiten
  have ht := hx.rowCoupling hm (pairedCov_hermitian ha hb R)
    (whiten_selected hp) (whiten_selected hq)
  rw [transpose_mul, Matrix.mul_assoc P.white, ← Matrix.mul_assoc _ _ Q.whiteᵀ,
    Matrix.mul_assoc P.white, rowSelection_mul] at ht
  exact ht

theorem standardCross_unit (D : Type*) [Fintype D] [DecidableEq D]
    (P : Whitening A c) (Q : Whitening B c) (h : (pairedCov A B R).PosSemidef) :
    EuclideanBound (standardCross D P Q R) 1 := by
  have ha : A.PosSemidef := h.submatrix Sum.inl
  have hb : B.PosSemidef := h.submatrix Sum.inr
  exact ((gaussianArray_sample D h).pairedCoupling (measurable_arrayFactor _ _)
    ha.isHermitian hb.isHermitian P Q).bound

/-- Admissibility of a slightly enlarged cross block gives a strict
contraction with the same gap in every number of columns. -/
theorem standardCross_strict (D : Type*) [Fintype D] [DecidableEq D]
    (P : Whitening A c) (Q : Whitening B c) (ht : 0 < t)
    (h : (pairedCov A B (t • R)).PosSemidef) :
    EuclideanBound (standardCross D P Q R) t⁻¹ := by
  have hh := (standardCross_unit D P Q h).smul t⁻¹
  rw [standardCross_smul, inv_smul_smul₀ ht.ne', abs_of_pos (inv_pos.mpr ht), mul_one] at hh
  exact hh

end ELU
