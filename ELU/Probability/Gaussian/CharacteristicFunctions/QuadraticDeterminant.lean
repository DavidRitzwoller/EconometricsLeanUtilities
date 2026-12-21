/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Determinant of the characteristic pencil for quadratic forms
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I : Type*} [Fintype I] [DecidableEq I] {M A L : Matrix I I ℝ} {w : I → ℝ}

/-- Determinant for a covariance matrix M and coefficient matrix A. -/
noncomputable def quadraticDet (M A : Matrix I I ℝ) : ℂ :=
  (1 - (2 * Complex.I) • Complex.ofRealHom.mapMatrix (M * A)).det

theorem quadraticDet_eq_prod (hl : L * Lᵀ = M) (hd : Lᵀ * A * L = diagonal w) :
    quadraticDet M A = ∏ i, (1 - 2 * Complex.I * w i) := by
  let f : Matrix I I ℝ →+* Matrix I I ℂ := Complex.ofRealHom.mapMatrix
  have he : 1 - (2 * Complex.I) • f (diagonal w) =
      diagonal fun i ↦ 1 - 2 * Complex.I * w i := by
    ext i j
    by_cases h : i = j <;> simp [f, RingHom.mapMatrix_apply, h, Matrix.smul_apply]
  change (1 - (2 * Complex.I) • f (M * A)).det = _
  rw [← hl, Matrix.mul_assoc, map_mul, ← Matrix.mul_smul, det_one_sub_mul_comm,
    Matrix.smul_mul, ← map_mul, hd, he, det_diagonal]

theorem quadratic_trace_sq (hl : L * Lᵀ = M) (hd : Lᵀ * A * L = diagonal w) :
    (M * A * M * A).trace = ∑ i, w i ^ 2 := by
  rw [← hl]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm L]
  have he : Lᵀ * (A * (L * (Lᵀ * A))) * L = diagonal w * diagonal w := by
    rw [← hd]
    simp only [Matrix.mul_assoc]
  rw [he, diagonal_mul_diagonal, trace_diagonal]
  simp [sq]

theorem product_linear_lower {J : Type*} (s : Finset J) (f : J → ℝ) (hf : ∀ i, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (hf i)))
    linarith only [mul_nonneg (hf i) (sum_nonneg (s := s) (fun j _ ↦ hf j))]

theorem quadraticDet_sq_lower (hl : L * Lᵀ = M) (hd : Lᵀ * A * L = diagonal w) :
    1 + 4 * (M * A * M * A).trace ≤ ‖quadraticDet M A‖ ^ 2 := by
  have he (x : ℝ) : ‖1 - 2 * Complex.I * (x : ℂ)‖ ^ 2 = 1 + 4 * x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [quadraticDet_eq_prod hl hd, quadratic_trace_sq hl hd, Complex.norm_prod, ← prod_pow, mul_sum]
  simp_rw [he]
  exact product_linear_lower _ _ (fun i ↦ by positivity)

end ELU
