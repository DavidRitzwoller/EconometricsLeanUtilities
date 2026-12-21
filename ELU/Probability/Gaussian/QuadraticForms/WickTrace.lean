/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Trace expressions for quadratic Wick contractions
-/

@[expose] public section
open Matrix Finset
namespace ELU
variable {I : Type*} [Fintype I] (A B M : Matrix I I ℝ)

theorem trace_pair (hm : ∀ i j, M i j = M j i) :
    (A * M).trace = ∑ i, ∑ j, A i j * M i j := by
  simp only [trace, diag_apply, Matrix.mul_apply]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hm j i]

theorem trace_sandwich (hm : ∀ i j, M i j = M j i) :
    (A * M * B * M).trace =
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * (B k l * (M i l * M j k)) := by
  simp only [Matrix.mul_assoc, trace, diag_apply, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦
    sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [hm l i]
  ring

/-- The two connected pairings have the same contraction if the
second coefficient matrix is symmetric. -/
theorem wick_trace (hb : ∀ i j, B i j = B j i) (hm : ∀ i j, M i j = M j i) :
    (∑ i, ∑ j, ∑ k, ∑ l, A i j * (B k l * (M i k * M j l + M i l * M j k))) =
      2 * (A * M * B * M).trace := by
  rw [trace_sandwich A B M hm, two_mul]
  simp only [mul_add, sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by rw [hb l k]

/-- An elementary Frobenius upper bound. -/
theorem trace_square_le : (A * A).trace ≤ ∑ i, ∑ j, A i j ^ 2 := by
  have he : (∑ i, ∑ j, A j i ^ 2) = ∑ i, ∑ j, A i j ^ 2 := sum_comm
  simp only [trace, diag_apply, Matrix.mul_apply]
  calc
    _ ≤ ∑ i, ∑ j, (A i j ^ 2 + A j i ^ 2) / 2 := by
      refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
      nlinarith [sq_nonneg (A i j - A j i)]
    _ = _ := by simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, he]; ring

end ELU
