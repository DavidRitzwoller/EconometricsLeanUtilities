/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Projections.CenteredQuadratic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entries, trace and zero sums of a centered covariance matrix

Centering subtracts the row and column means and restores the grand
mean. The trace calculation uses cyclicity and idempotence.
-/

@[expose] public section
open Matrix Finset
open scoped Matrix
namespace ELU

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

/-- Left multiplication subtracts the column averages. -/
theorem centering_mul_apply (i j : Fin n) :
    (centeringMatrix n * A) i j = A i j - (∑ l, A l j) / n :=
  sum_centerWeight_mul (fun l ↦ A l j) i

/-- Right multiplication subtracts the row averages. -/
theorem mul_centering_apply (i j : Fin n) :
    (A * (centeringMatrix n)ᵀ) i j = A i j - (∑ l, A i l) / n := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, mul_comm (A i _)]
  exact sum_centerWeight_mul (fun l ↦ A i l) j

/-- Entrywise change when both dimensions are centered. -/
theorem centered_entry_sub (i j : Fin n) :
    (centeringMatrix n * A * (centeringMatrix n)ᵀ) i j - A i j =
      -((∑ l, A i l) / n) - (∑ l, A l j) / n +
        (∑ k, ∑ l, A k l) / (n : ℝ) ^ 2 := by
  simp only [mul_centering_apply, centering_mul_apply, sum_sub_distrib, ← Finset.sum_div]
  rw [sum_comm (f := fun l k ↦ A k l)]
  ring

/-- The centered matrix has zero row sums. -/
theorem centered_row_sum (i : Fin n) :
    (∑ j, (centeringMatrix n * A * (centeringMatrix n)ᵀ) i j) = 0 := by
  simp only [mul_centering_apply]
  exact sum_center (fun j ↦ (centeringMatrix n * A) i j)

/-- Trace loss equals the sum of all entries divided by the sample size. -/
theorem centered_trace :
    (∑ i, (centeringMatrix n * A * (centeringMatrix n)ᵀ) i i) =
      (∑ i, A i i) - (∑ i, ∑ j, A i j) / n := by
  change (centeringMatrix n * A * (centeringMatrix n)ᵀ).trace = _
  rw [trace_mul_cycle, centering_transpose, centering_mul_self, trace_mul_comm]
  have ht : A * centeringMatrix n = A * (centeringMatrix n)ᵀ := by rw [centering_transpose]
  rw [ht]
  simp only [Matrix.trace, diag_apply, mul_centering_apply, sum_sub_distrib, ← Finset.sum_div]

/-- Each entry changes by at most twice the row-mean bound plus the
absolute grand mean. -/
theorem centered_entry_bound (h : A.IsHermitian) {b : ℝ}
    (hr : ∀ i, (∑ j, |A i j|) / n ≤ b) (i j : Fin n) :
    |(centeringMatrix n * A * (centeringMatrix n)ᵀ) i j - A i j| ≤
      2 * b + |(∑ k, ∑ l, A k l) / (n : ℝ) ^ 2| := by
  have he (k : Fin n) : A k j = A j k := h.apply _ _
  have hu (k : Fin n) : |(∑ l, A k l) / n| ≤ b := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
    exact (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans (hr k)
  rw [centered_entry_sub]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_sub _ _).trans ?_
  simp only [abs_neg, he]
  linarith [hu i, hu j]

/-- The covariance after empirical centering remains positive semidefinite. -/
theorem centering_posSemidef (h : A.PosSemidef) :
    (centeringMatrix n * A * (centeringMatrix n)ᵀ).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact h.mul_mul_conjTranspose_same _

/-- A row-sum bound for the original covariance bounds every eigenvalue
of the centered covariance. -/
theorem centering_eigenvalue_le (h : A.PosSemidef) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ i, (∑ j, |A i j|) ≤ C) (i : Fin n) :
    (centering_posSemidef A h).1.eigenvalues i ≤ C := by
  have hu := centered_quadratic_le (A := A) hc
    (fun x ↦ (le_abs_self _).trans (abs_quadratic_le_of_rows h.1 hb x))
  have hh := centering_posSemidef A h
  refine (eigenvalue_bounds (c := 0) hh.1 (fun x ↦ ?_) hu i).2
  rw [zero_mul, ← real_quadratic_apply]
  exact hh.dotProduct_mulVec_nonneg x

end ELU
