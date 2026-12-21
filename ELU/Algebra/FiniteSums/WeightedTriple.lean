/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FiniteSums.TripleCancellation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cancellation over triples under an absolute row-sum bound
-/

@[expose] public section
open Finset
namespace ELU

variable {I : Type*} {P Q D : ℝ}

noncomputable def tripleMass (a : I → I → ℝ) (i j k : I) :=
  |a i j| + |a i k| + |a j k|

theorem tripleMass_nonneg (a : I → I → ℝ) (i j k : I) : 0 ≤ tripleMass a i j k :=
  add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)

theorem tripleMass_repeat (a : I → I → ℝ) (hd : ∀ i, a i i = 1) (i j k : I)
    (h : ¬(i ≠ j ∧ i ≠ k ∧ j ≠ k)) : 1 ≤ tripleMass a i j k := by
  unfold tripleMass
  by_cases hij : i = j
  · rw [hij, hd, abs_one]
    linarith [abs_nonneg (a j k)]
  by_cases hik : i = k
  · rw [hik, hd, abs_one]
    linarith [abs_nonneg (a k j), abs_nonneg (a j k)]
  have hjk : j = k := Classical.byContradiction fun hne ↦ h ⟨hij,hik,hne⟩
  rw [hjk, hd, abs_one]
  linarith [abs_nonneg (a i k)]

variable [Fintype I]

theorem tripleMass_sum (a : I → I → ℝ) (hs : ∀ i, ∑ j, |a i j| ≤ D) :
    (∑ i, ∑ j, ∑ k, tripleMass a i j k) ≤ 3 * (Fintype.card I : ℝ) ^ 2 * D := by
  have h : (∑ i, ∑ j, |a i j|) ≤ (Fintype.card I : ℝ) * D := by
    simpa only [sum_const, card_univ, nsmul_eq_mul] using sum_le_sum (s := univ) fun i _ ↦ hs i
  simp only [tripleMass, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  linarith only [hh]

/-- A correction whose unrestricted sum vanishes costs only the repeated indices.
For distinct triples the error is linear in the sum of three absolute entries. -/
theorem weighted_triple_cancellation [DecidableEq I] (a : I → I → ℝ) (f g : I → I → I → ℝ)
    (hs : ∀ i, ∑ j, |a i j| ≤ D) (hd : ∀ i, a i i = 1)
    (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hg : ∀ i j k, |g i j k| ≤ P) (hz : ∑ i, ∑ j, ∑ k, g i j k = 0)
    (he : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      |f i j k - g i j k| ≤ tripleMass a i j k * P + Q) :
    |∑ i, ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j k else 0| ≤
      3 * (Fintype.card I : ℝ) ^ 2 * D * P + (Fintype.card I : ℝ) ^ 3 * Q := by
  let t (i j k : I) := if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j k else 0
  have h (i j k : I) : |t i j k - g i j k| ≤ tripleMass a i j k * P + Q := by
    unfold t
    split
    next hn => exact he i j k hn.1 hn.2.1 hn.2.2
    next hn =>
      rw [zero_sub, abs_neg]
      exact (hg i j k).trans ((le_mul_of_one_le_left hp (tripleMass_repeat a hd i j k hn)).trans
        (le_add_of_nonneg_right hq))
  change |∑ i, ∑ j, ∑ k, t i j k| ≤ _
  rw [← sub_zero (∑ i, ∑ j, ∑ k, t i j k), ← hz]
  simp only [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ h i j k))).trans ?_)
  simp only [sum_add_distrib, ← Finset.sum_mul, sum_const, card_univ, nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (tripleMass_sum a hs) hp) (le_of_eq (by ring))

end ELU
