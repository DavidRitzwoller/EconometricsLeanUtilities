/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.TensorProducts.WordPrepend
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Differences of tensor powers of contractions

Expose each changed slot once. At degrees at least two, retain a
second cross factor before summing or maximizing over the degrees.
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I J : Type*} [Fintype I] [Fintype J] {S T : Matrix I J ℝ} {r b e : ℝ}

theorem wordPower_change (hr : 0 ≤ r) (hs : EuclideanBound S r) (ht : EuclideanBound T r)
    (he : 0 ≤ e) (hc : EuclideanBound (S - T) e) (m : ℕ) :
    EuclideanBound (wordPower S (m + 1) - wordPower T (m + 1)) ((m + 1 : ℝ) * r ^ m * e) := by
  induction m with
  | zero =>
    rw [wordPower_sub_succ, show wordPower S 0 = wordPower T 0 by
      ext u v; simp [wordPower, wordMatrix], sub_self, show wordPrepend T
      (0 : Matrix (Fin 0 → I) (Fin 0 → J) ℝ) = 0 by ext; simp [wordPrepend], add_zero]
    simpa only [Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one] using
      hc.prepend (ht.wordPower 0)
  | succ m ih =>
    rw [wordPower_sub_succ]
    have h := (hc.prepend (hs.wordPower (m + 1))).add (ht.prepend ih)
      (by positivity) (by positivity)
    convert h using 1
    rw [Nat.cast_succ, pow_succ]
    ring

/-- A geometric bound uniform over all tensor degrees, including r = 0. -/
theorem degree_geometric_bound (hr : 0 ≤ r) (hr' : r < 1) (m : ℕ) :
    (m + 1 : ℝ) * r ^ m ≤ 1 / (1 - r) := by
  have h (k : ℕ) : (k + 1 : ℝ) * r ^ k * (1 - r) ≤ 1 - r ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hp := mul_le_mul_of_nonneg_right (pow_le_one₀ hr hr'.le (n := k + 1))
        (sub_nonneg.mpr hr'.le)
      rw [Nat.cast_succ, pow_succ r (k + 1)]
      have ht := mul_le_mul_of_nonneg_right ih hr
      rw [pow_succ r k] at ht hp ⊢
      linarith only [ht,hp]
  rw [le_div_iff₀ (sub_pos.mpr hr')]
  exact (h m).trans (sub_le_self _ (pow_nonneg hr _))

theorem wordPower_change_two (hr : 0 ≤ r) (hs : EuclideanBound S r)
    (ht : EuclideanBound T r) (hb : 0 ≤ b) (hs' : EuclideanBound S b)
    (ht' : EuclideanBound T b) (he : 0 ≤ e) (hc : EuclideanBound (S - T) e) (m : ℕ) :
    EuclideanBound (wordPower S (m + 2) - wordPower T (m + 2))
      ((m + 2 : ℝ) * r ^ m * b * e) := by
  rw [wordPower_sub_succ]
  have h1 := hc.prepend (hs'.prepend (hs.wordPower m))
  rw [← wordPower_succ] at h1
  have h2 := ht'.prepend (wordPower_change hr hs ht he hc m)
  convert h1.add h2 (by positivity) (by positivity) using 1
  ring

theorem wordPower_uniform_change (hr : 0 ≤ r) (hr' : r < 1) (hs : EuclideanBound S r)
    (ht : EuclideanBound T r) (hb : 0 ≤ b) (hs' : EuclideanBound S b)
    (ht' : EuclideanBound T b) (he : 0 ≤ e) (hc : EuclideanBound (S - T) e)
    {m : ℕ} (hm : 2 ≤ m) :
    EuclideanBound (wordPower S m - wordPower T m) (2 / (1 - r) * b * e) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hx := degree_geometric_bound hr hr' m
  refine (wordPower_change_two hr hs ht hb hs' ht' he hc m).mono (by positivity) ?_
  apply mul_le_mul_of_nonneg_right _ he
  apply mul_le_mul_of_nonneg_right _ hb
  rw [show 2 / (1 - r) = 2 * (1 / (1 - r)) by ring]
  linarith only [hx, mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hr m)]

end ELU
