/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Comparison.BlockWhitening
public import ELU.Algebra.TensorProducts.RepeatedOperator
public import ELU.Algebra.TensorProducts.MatrixBoundSum
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FieldSimp

/-!
# Standardization of the cross block of a paired covariance
-/

@[expose] public section
open Matrix Real Finset
open scoped Matrix
namespace ELU

variable {I J D K : Type*} {A : Matrix I I ℝ} {B : Matrix J J ℝ}
  {R T : Matrix I J ℝ} {c e : ℝ}

/-- Covariance on the disjoint union of the two margins. -/
noncomputable abbrev pairedCov (A : Matrix I I ℝ) (B : Matrix J J ℝ) (R : Matrix I J ℝ) :=
  Matrix.fromBlocks A R Rᵀ B

theorem pairedCov_hermitian (ha : A.IsHermitian) (hb : B.IsHermitian) (R : Matrix I J ℝ) :
    (pairedCov A B R).IsHermitian :=
  IsHermitian.fromBlocks ha (by simp) hb

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A fixed whitening and its inverse. The bound is uniform over the
choice of factor and all cross blocks with these margins. -/
structure Whitening (A : Matrix I I ℝ) (c : ℝ) where
  factor : Matrix I I ℝ
  white : Matrix I I ℝ
  inverse : factor * white = 1
  whiten : white * A * whiteᵀ = 1
  bound : EuclideanBound white (√c)⁻¹

theorem whitening_exists (ha : A.PosDef) (hc : 0 < c)
    (hl : ∀ x : I → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * A i j * x j) :
    Nonempty (Whitening A c) := by
  obtain ⟨R,W,hr,hw,hb⟩ := block_whitening ha hc hl (Function.injective_id (α := I))
  exact ⟨⟨R,W,hr,hw,hb⟩⟩

theorem Whitening.factor_cov (P : Whitening A c) : P.factor * P.factorᵀ = A := by
  calc
    _ = P.factor * (P.white * A * P.whiteᵀ) * P.factorᵀ := by rw [P.whiten, Matrix.mul_one]
    _ = _ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, P.inverse, Matrix.one_mul,
        Matrix.mul_assoc, ← transpose_mul, P.inverse, transpose_one, Matrix.mul_one]

variable (D : Type*) [DecidableEq D] (P : Whitening A c) (Q : Whitening B c)

/-- The standardized cross-covariance with one copy per independent column. -/
noncomputable def standardCross (R : Matrix I J ℝ) :=
  repeatMatrix D (P.white * R * Q.whiteᵀ)

theorem standardCross_sub (R T : Matrix I J ℝ) :
    standardCross D P Q (R - T) = standardCross D P Q R - standardCross D P Q T := by
  ext a b
  simp only [standardCross, Matrix.mul_sub, Matrix.sub_mul, repeatMatrix, Matrix.of_apply,
    Matrix.sub_apply, sub_mul]

theorem standardCross_sum (s : Finset K) (U : K → Matrix I J ℝ) :
    standardCross D P Q (∑ k ∈ s, U k) = ∑ k ∈ s, standardCross D P Q (U k) := by
  ext a b
  simp only [standardCross, Matrix.mul_sum, Matrix.sum_mul, repeatMatrix, Matrix.of_apply,
    Matrix.sum_apply, Finset.sum_mul]

theorem standardCross_smul (t : ℝ) (R : Matrix I J ℝ) :
    standardCross D P Q (t • R) = t • standardCross D P Q R := by
  ext a b
  simp only [standardCross, Matrix.mul_smul, Matrix.smul_mul, repeatMatrix, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem standardCross_bound [Fintype D] (hc : 0 < c) (hr : EuclideanBound R e) :
    EuclideanBound (standardCross D P Q R) (e / c) := by
  have hh := (P.bound.mul hr).mul Q.bound.transpose
  rw [mul_comm (√c)⁻¹ e, mul_assoc, ← mul_inv, Real.mul_self_sqrt hc.le,
    ← div_eq_mul_inv] at hh
  exact hh.repeat D

end ELU
