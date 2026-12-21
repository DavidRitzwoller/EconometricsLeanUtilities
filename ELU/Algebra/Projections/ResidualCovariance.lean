/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Regression.GaussianRegression
public import ELU.Statistics.Regression.ResidualProjection
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Spectral bounds for the covariance after regression

Complete a square in the leading coordinate. Setting it to the negative
of the cross term gives the lower bound. Setting it to zero gives the
upper bound, with the original spectral constants in both cases.
-/

@[expose] public section
open Finset Matrix
open scoped Matrix
namespace ELU

variable {I : Type*} [Fintype I]

/-- Double sum form of the quadratic expression in the definition of
positive definiteness for real matrices. -/
theorem real_quadratic_apply (A : Matrix I I ℝ) (x : I → ℝ) :
    star x ⬝ᵥ (A *ᵥ x) = ∑ i, ∑ k, x i * A i k * x k := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum, mul_assoc]

/-- A strictly positive quadratic lower bound gives positive definiteness. -/
theorem posDef_of_quadratic_lower {A : Matrix I I ℝ} (ha : A.IsHermitian) {c : ℝ}
    (hc : 0 < c) (hl : ∀ x : I → ℝ,
      c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ k, x i * A i k * x k) : A.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ha fun x hx ↦ ?_
  rw [real_quadratic_apply]
  exact (mul_pos hc (sum_sq_pos_of_ne_zero hx)).trans_le (hl x)

variable {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- The residual covariance is symmetric whenever the initial matrix is. -/
theorem residualCov_isHermitian (hs : B.IsHermitian) :
    (residualCov B 0 Fin.succ).IsHermitian := by
  apply IsHermitian.ext
  intro i k
  have he : B k.succ i.succ = B i.succ k.succ := hs.apply _ _
  simp only [star_trivial, residualCov, Matrix.of_apply, he, mul_comm]

/-- Completing the square identifies the quadratic form of the Schur complement. -/
theorem residualCov_quadratic (hs : B.IsHermitian) (hd : B 0 0 = 1)
    (z : ℝ) (x : Fin n → ℝ) :
    let y : Fin (n + 1) → ℝ := Fin.cons z x
    (∑ i, ∑ k, y i * B i k * y k) =
      (z + ∑ j, B 0 j.succ * x j) ^ 2 +
        ∑ i, ∑ k, x i * residualCov B 0 Fin.succ i k * x k := by
  intro y
  have hs' (j : Fin n) : B j.succ 0 = B 0 j.succ := hs.apply _ _
  let t := fun j : Fin n ↦ B 0 j.succ * x j
  have h0 (j : Fin n) : x j * B j.succ 0 * z = z * t j := by rw [hs']; unfold t; ring
  have he (i k : Fin n) :
      x i * B i.succ k.succ * x k =
        t i * t k + x i * residualCov B 0 Fin.succ i k * x k := by
    simp only [t, residualCov, Matrix.of_apply]
    ring
  simp only [y, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hd, mul_one, h0, he]
  simp only [Finset.sum_add_distrib, mul_assoc z, ← Finset.mul_sum, ← Finset.sum_mul,
    t]
  ring

/-- A lower quadratic bound passes to the residual covariance with no loss. -/
theorem residualCov_lower (hs : B.IsHermitian) (hd : B 0 0 = 1) {c : ℝ}
    (hc : 0 ≤ c) (hl : ∀ y : Fin (n + 1) → ℝ,
      c * (∑ i, y i ^ 2) ≤ ∑ i, ∑ k, y i * B i k * y k) (x : Fin n → ℝ) :
    c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ k, x i * residualCov B 0 Fin.succ i k * x k := by
  let z := -(∑ j, B 0 j.succ * x j)
  have he := hl (Fin.cons z x)
  rw [residualCov_quadratic hs hd z x, Fin.sum_univ_succ] at he
  simp only [Fin.cons_zero, Fin.cons_succ, z, neg_add_cancel, zero_pow (by decide : 2 ≠ 0),
    zero_add] at he
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hc).trans he

/-- The upper quadratic bound also passes to the residual covariance. -/
theorem residualCov_upper (hs : B.IsHermitian) (hd : B 0 0 = 1) {C : ℝ}
    (hu : ∀ y : Fin (n + 1) → ℝ,
      (∑ i, ∑ k, y i * B i k * y k) ≤ C * (∑ i, y i ^ 2)) (x : Fin n → ℝ) :
    (∑ i, ∑ k, x i * residualCov B 0 Fin.succ i k * x k) ≤ C * (∑ i, x i ^ 2) := by
  have he := hu (Fin.cons (0 : ℝ) x)
  rw [residualCov_quadratic hs hd 0 x] at he
  have hz : ∑ i, (Fin.cons (0 : ℝ) x i) ^ 2 = ∑ i, x i ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp
  rw [hz] at he
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans he

end ELU
