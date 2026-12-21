/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Matrices.SpectralBounds
public import ELU.Algebra.Matrices.WeightBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trace and squared Frobenius norm after regression

Subtracting the outer product of the leading row changes both sums
by bounded amounts if the covariance has bounded spectrum.
-/

@[expose] public section
open Matrix Finset Real
namespace ELU

variable {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {C : ℝ}

/-- Squared length of the leading row after dropping the diagonal entry. -/
theorem offDiag_row_sum_sq_le (h : B.IsHermitian) (hb : ∀ j, |h.eigenvalues j| ≤ C) :
    (∑ j : Fin n, B 0 j.succ ^ 2) ≤ C ^ 2 := by
  have he := row_sum_sq_le h hb 0
  rw [Fin.sum_univ_succ] at he
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans he

/-- Exact trace loss for a correlation matrix. -/
theorem residualCov_trace (hd : ∀ i, B i i = 1) :
    (∑ j, residualCov B 0 Fin.succ j j) =
      (n : ℝ) - ∑ j : Fin n, B 0 j.succ ^ 2 := by
  simp [residualCov, hd, sum_sub_distrib, sq]

/-- Direct expansion of the squared Frobenius norm of a rank-one correction. -/
theorem frobenius_sq_sub_outer {I : Type*} [Fintype I] (A : Matrix I I ℝ) (v : I → ℝ) :
    (∑ i, ∑ j, (A i j - v i * v j) ^ 2) =
      (∑ i, ∑ j, A i j ^ 2) - 2 * (∑ i, ∑ j, v i * A i j * v j) + (∑ i, v i ^ 2) ^ 2 := by
  have he (i j : I) : (A i j - v i * v j) ^ 2 =
      A i j ^ 2 - 2 * (v i * A i j * v j) + v i ^ 2 * v j ^ 2 := by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Restrict a nonnegative quadratic form with a common upper bound to
the lower right principal submatrix. -/
theorem principal_quadratic_bounds
    (hl : ∀ y : Fin (n + 1) → ℝ, 0 ≤ ∑ i, ∑ j, y i * B i j * y j)
    (hu : ∀ y : Fin (n + 1) → ℝ,
      (∑ i, ∑ j, y i * B i j * y j) ≤ C * (∑ i, y i ^ 2))
    (v : Fin n → ℝ) :
    0 ≤ (∑ i, ∑ j, v i * B i.succ j.succ * v j) ∧
      (∑ i, ∑ j, v i * B i.succ j.succ * v j) ≤ C * (∑ i, v i ^ 2) := by
  simpa [Fin.sum_univ_succ] using
    And.intro (hl (Fin.cons 0 v)) (hu (Fin.cons 0 v))

/-- Dimension-free bound for the change in squared Frobenius norm.
The bound uses the common spectral bound on the original matrix. -/
theorem residualCov_frobenius_bound (h : B.IsHermitian) (hc : 0 ≤ C)
    (hb : ∀ j, |h.eigenvalues j| ≤ C)
    (hl : ∀ y : Fin (n + 1) → ℝ, 0 ≤ ∑ i, ∑ j, y i * B i j * y j)
    (hu : ∀ y : Fin (n + 1) → ℝ,
      (∑ i, ∑ j, y i * B i j * y j) ≤ C * (∑ i, y i ^ 2)) :
    |(∑ i, ∑ j, residualCov B 0 Fin.succ i j ^ 2) -
      (∑ i : Fin n, ∑ j : Fin n, B i.succ j.succ ^ 2)| ≤ 2 * C ^ 3 + C ^ 4 := by
  let v := fun i : Fin n ↦ B 0 i.succ
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ B i.succ j.succ
  have hv : (∑ i, v i ^ 2) ≤ C ^ 2 := offDiag_row_sum_sq_le h hb
  have hv' : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs := pow_le_pow_left₀ hv' hv 2
  have he : 0 ≤ (∑ i, ∑ j, v i * A i j * v j) ∧
      (∑ i, ∑ j, v i * A i j * v j) ≤ C * (∑ i, v i ^ 2) :=
    principal_quadratic_bounds hl hu v
  change |(∑ i, ∑ j, (A i j - v i * v j) ^ 2) - (∑ i, ∑ j, A i j ^ 2)| ≤ _
  rw [frobenius_sq_sub_outer]
  have ht := he.2.trans (mul_le_mul_of_nonneg_left hv hc)
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (∑ i, v i ^ 2), pow_nonneg hc 4],
    by nlinarith [he.1, pow_nonneg hc 3]⟩

/-- The sum of squares of the lower right block grows linearly in the
block size when the entire matrix has fixed quadratic bounds. -/
theorem principal_sum_sq_bounds (h : B.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ y : Fin (n + 1) → ℝ,
      c * (∑ i, y i ^ 2) ≤ ∑ i, ∑ j, y i * B i j * y j)
    (hu : ∀ y : Fin (n + 1) → ℝ,
      (∑ i, ∑ j, y i * B i j * y j) ≤ C * (∑ i, y i ^ 2)) :
    (n : ℝ) * c ^ 2 ≤ (∑ i : Fin n, ∑ j : Fin n, B i.succ j.succ ^ 2) ∧
      (∑ i : Fin n, ∑ j : Fin n, B i.succ j.succ ^ 2) ≤ (n : ℝ) * C ^ 2 := by
  have ha := h.submatrix (Fin.succ : Fin n → Fin (n + 1))
  have he := eigenvalue_bounds (c := c) (C := C) ha
    (fun x ↦ by simpa [Fin.sum_univ_succ] using hl (Fin.cons 0 x))
    (fun x ↦ by simpa [Fin.sum_univ_succ] using hu (Fin.cons 0 x))
  have ht := sum_sq_between hc he
  rw [sum_eigenvalues_sq ha] at ht
  exact ht

end ELU
