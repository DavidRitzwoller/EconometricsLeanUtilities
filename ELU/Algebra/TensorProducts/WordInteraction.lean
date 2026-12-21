/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.TensorProducts.WordDifference
import Mathlib.Tactic.Ring

/-!
# Interaction of distinct summands in a tensor power

Expand the first slot in the components of the cross matrix. In
each summand the remaining slots contribute a difference that
vanishes when all other components vanish.
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I J K : Type*} [Fintype K] {S : Matrix I J ℝ} {U : K → Matrix I J ℝ}
  {b c : K → ℝ} {r : ℝ}

theorem wordPower_interaction_eq (hu : S = ∑ k, U k) (m : ℕ) :
    wordPower S (m + 1) - ∑ k, wordPower (U k) (m + 1) =
      ∑ k, wordPrepend (U k) (wordPower S m - wordPower (U k) m) := by
  simp_rw [wordPrepend_sub, sum_sub_distrib, ← wordPrepend_sum, ← hu, wordPower_succ]

variable [Fintype I] [Fintype J]

theorem EuclideanBound.omit_component (hu : S = ∑ k, U k) (hb : ∀ k, 0 ≤ b k)
    (hd : ∀ k, EuclideanBound (U k) (b k)) (k : K) :
    EuclideanBound (S - U k) ((∑ j, b j) - b k) := by
  classical
  rw [hu, ← sum_erase_eq_sub (mem_univ k), ← sum_erase_eq_sub (mem_univ k)]
  exact EuclideanBound.sum _ hd hb

theorem wordPower_interaction (hr : 0 ≤ r) (hs : EuclideanBound S r)
    (hu : S = ∑ k, U k) (ht : ∀ k, EuclideanBound (U k) r)
    (hb : ∀ k, 0 ≤ b k) (hd : ∀ k, EuclideanBound (U k) (b k))
    (hc : ∀ k, 0 ≤ c k) (he : ∀ k, EuclideanBound (S - U k) (c k)) (m : ℕ) :
    EuclideanBound (wordPower S (m + 2) - ∑ k, wordPower (U k) (m + 2))
      ((m + 1 : ℝ) * r ^ m * ∑ k, b k * c k) := by
  rw [wordPower_interaction_eq hu, Finset.mul_sum]
  apply EuclideanBound.sum
  · intro k
    have h := (hd k).prepend (wordPower_change hr hs (ht k) (hc k) (he k) m)
    convert h using 1
    ring
  · intro k
    have := hb k
    have := hc k
    positivity

theorem wordPower_uniform_interaction (hr : 0 ≤ r) (hr' : r < 1)
    (hs : EuclideanBound S r) (hu : S = ∑ k, U k) (ht : ∀ k, EuclideanBound (U k) r)
    (hb : ∀ k, 0 ≤ b k) (hd : ∀ k, EuclideanBound (U k) (b k))
    (hc : ∀ k, 0 ≤ c k) (he : ∀ k, EuclideanBound (S - U k) (c k))
    {m : ℕ} (hm : 2 ≤ m) :
    EuclideanBound (wordPower S m - ∑ k, wordPower (U k) m)
      (1 / (1 - r) * ∑ k, b k * c k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hbc : 0 ≤ ∑ k, b k * c k := sum_nonneg fun k _ ↦ mul_nonneg (hb k) (hc k)
  exact (wordPower_interaction hr hs hu ht hb hd hc he m).mono (by positivity)
    (mul_le_mul_of_nonneg_right (degree_geometric_bound hr hr' m) hbc)

end ELU
