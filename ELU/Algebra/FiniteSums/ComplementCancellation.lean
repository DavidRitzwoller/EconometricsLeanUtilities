/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FiniteSums.RowAggregation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Cancellation over the complement of a sparse set

Centering makes the complete linear sum vanish. Bound the sum
over the missing entries using the nonzero entries and a remainder.
-/

@[expose] public section
open Finset
namespace ELU

variable {I : Type*} [Fintype I] {x : I → ℝ} {s : ℕ} {B C : ℝ}

/-- A centered vector cancels additive pair effects. -/
theorem sum_centered_pair (hx : ∑ i, x i = 0) (f : I → ℝ) :
    (∑ i, ∑ k, x i * x k * ((f i + f k) / 2)) = 0 := by
  have he (i k : I) : x i * x k * ((f i + f k) / 2) =
      x i * f i / 2 * x k + x i * (x k * f k / 2) := by ring
  simp_rw [he, sum_add_distrib, ← mul_sum, hx, mul_zero, sum_const_zero, zero_add]
  rw [← sum_mul, hx, zero_mul]

/-- On the zero entries of a reference matrix, bound a sum by the
absolute remainder over the full matrix plus the sparse linear part. -/
theorem abs_zero_entries_of_cancellation [DecidableEq I]
    (a f g : I → I → ℝ) (hs : ∀ i, #{k | k ≠ i ∧ a i k ≠ 0} ≤ s)
    (hg : (∑ i, ∑ k, g i k) = 0) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (h1 : ∀ i k, |g i k| ≤ B) (h2 : ∀ i k, a i k = 0 → |f i k - g i k| ≤ C) :
    |∑ i, ∑ k, if a i k = 0 then f i k else 0| ≤
      (Fintype.card I : ℝ) * (((s : ℝ) + 1) * B) + (Fintype.card I : ℝ) ^ 2 * C := by
  let u (i k : I) := if a i k = 0 then 0 else g i k
  let v (i k : I) := if a i k = 0 then f i k - g i k else 0
  have hu := abs_double_sum_le_of_sparse a u hs (by intro i k h; simp [u, h]) hb
    (by intro i k; unfold u; split <;> simp [hb, h1])
  have hv : |∑ i, ∑ k, v i k| ≤ (Fintype.card I : ℝ) ^ 2 * C := by
    rw [sq, mul_assoc]
    apply abs_double_sum_le_of_rows
    intro i
    have h (k : I) : |v i k| ≤ C := by
      unfold v
      split
      · exact h2 i k ‹_›
      · simpa using hc
    simpa using sum_le_sum (s := univ) (fun k _ ↦ h k)
  have he (i k : I) : (if a i k = 0 then f i k else 0) = g i k - u i k + v i k := by
    unfold u v
    split <;> ring
  simp_rw [he, sum_add_distrib, sum_sub_distrib]
  rw [hg, zero_sub]
  exact (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact hu) hv)

end ELU
