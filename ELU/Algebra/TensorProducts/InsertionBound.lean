/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.TensorProducts.InsertionInteraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform bound on the interaction after one insertion
-/

@[expose] public section
open Matrix Finset Real
namespace ELU

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  {S T D : Matrix I J ℝ} {U V : K → Matrix I J ℝ} {b c : K → ℝ} {r e : ℝ}

noncomputable def insertionConstant (r : ℝ) := 3 * (1 / (1 - √r)) ^ 2

theorem insertionConstant_nonneg (r : ℝ) : 0 ≤ insertionConstant r := by
  unfold insertionConstant
  positivity

theorem insertion_degree_bound (hr : 0 ≤ r) (hr' : r < 1) (m : ℕ) :
    ((m : ℝ) + 3) * (m + 1) * r ^ m ≤ insertionConstant r := by
  have h := degree_geometric_bound (sqrt_nonneg r) (by simpa using sqrt_lt_sqrt hr hr') m
  have ht := pow_le_pow_left₀ (by positivity) h 2
  calc
    _ ≤ (3 * ((m : ℝ) + 1)) * (m + 1) * r ^ m := by
      gcongr
      linarith only [Nat.cast_nonneg (α := ℝ) m]
    _ = 3 * (((m : ℝ) + 1) * √r ^ m) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm m, pow_mul, sq_sqrt hr]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by norm_num)

theorem insertion_uniform (hr : 0 ≤ r) (hr' : r < 1)
    (hs : WordComponents S U r b c) (ht : WordComponents T V r b c)
    (he : 0 ≤ e) (hd : EuclideanBound D e) (hb : ∀ k, 0 ≤ b k)
    (hc : ∀ k, 0 ≤ c k) {m : ℕ} (hm : 1 ≤ m) :
    EuclideanBound (wordInsertion S T D m - ∑ k, wordInsertion (U k) (V k) D m)
      (insertionConstant r * e * ∑ k, b k * c k) := by
  have hp := sum_nonneg (s := univ) fun k _ ↦ mul_nonneg (hb k) (hc k)
  rcases eq_or_lt_of_le hm with h | h
  · subst m
    rw [insertion_interaction_one hs.sum ht.sum]
    exact euclideanBound_of_sum_sq (by simp [sq_nonneg])
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m from h)
  exact (insertion_interaction hr hs ht he hd hb hc n).mono (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (insertion_degree_bound hr hr' n) he) hp)

end ELU
