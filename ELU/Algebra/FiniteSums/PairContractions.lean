/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FiniteSums.CrossSupport
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two pair contractions with joint selection weights
-/

@[expose] public section
open Finset
namespace ELU

variable {I : Type*} [Fintype I] {D p : ℝ}

/-- Coefficient from the two cross pairings. -/
noncomputable def crossPair (w : I → I → ℝ) (i j k l : I) : ℝ :=
  w i k * w j l + w i l * w j k

omit [Fintype I] in
theorem crossPair_comm (w : I → I → ℝ) (hsym : ∀ i j, w i j = w j i) (i j k l : I) :
    crossPair w i j k l = crossPair w k l i j := by
  unfold crossPair
  rw [hsym i k, hsym j l, hsym i l, hsym j k, mul_comm (w l i)]

theorem crossPair_row (w : I → I → ℝ) (hw : ∀ i, (∑ j, |w i j|) ≤ D) (i j : I) :
    (∑ k, ∑ l, |crossPair w i j k l|) ≤ 2 * D ^ 2 := by
  have ht : (∑ k, ∑ l, |w i k| * |w j l|) ≤ D ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    exact mul_le_mul (hw i) (hw j) (sum_nonneg fun _ _ ↦ abs_nonneg _)
      (le_trans (sum_nonneg fun _ _ ↦ abs_nonneg _) (hw i))
  have ht' : (∑ k, ∑ l, |w i l| * |w j k|) ≤ D ^ 2 := by rw [sum_comm]; exact ht
  have he (k l : I) : |crossPair w i j k l| ≤ |w i k| * |w j l| + |w i l| * |w j k| := by
    rw [← abs_mul, ← abs_mul]
    exact abs_add_le _ _
  refine (sum_le_sum fun k _ ↦ sum_le_sum fun l _ ↦ he k l).trans ?_
  simp only [sum_add_distrib, two_mul]
  exact add_le_add ht ht'

theorem crossPair_total (w : I → I → ℝ) (hw : ∀ i, (∑ j, |w i j|) ≤ D) :
    (∑ i, ∑ j, ∑ k, ∑ l, |crossPair w i j k l|) ≤
      2 * (Fintype.card I : ℝ) ^ 2 * D ^ 2 := by
  refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ crossPair_row w hw i j).trans_eq ?_
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ]
  ring

variable [DecidableEq I] {s : ℕ}

theorem crossPair_support (a w : I → I → ℝ)
    (hs : ∀ i, #{j | j ≠ i ∧ a i j ≠ 0} ≤ s) (hw : ∀ i, (∑ j, |w i j|) ≤ D) :
    (∑ i, ∑ j, ∑ k, ∑ l, |crossPair w i j k l| * entrySupport (a i j)) ≤
      2 * Fintype.card I * ((s : ℝ) + 1) * D ^ 2 := by
  simp_rw [← Finset.sum_mul]
  have he (i : I) :
      (∑ j, (∑ k, ∑ l, |crossPair w i j k l|) * entrySupport (a i j)) ≤
        2 * D ^ 2 * ((s : ℝ) + 1) := by
    refine (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (crossPair_row w hw i j) (entrySupport_nonneg (a i j))).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_entrySupport _ i (hs i)) (by positivity)
  refine (sum_le_sum fun i _ ↦ he i).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, card_univ]
  ring

/-- Bound the joint probability by one on either support and by a
common envelope away from both supports. -/
theorem crossPair_weighted (a w : I → I → ℝ) (f : I → I → I → I → ℝ)
    (hs : ∀ i, #{j | j ≠ i ∧ a i j ≠ 0} ≤ s)
    (hw : ∀ i, (∑ j, |w i j|) ≤ D) (hsym : ∀ i j, w i j = w j i)
    (hp : 0 ≤ p) (hf : ∀ i j k l, |f i j k l| ≤ 1)
    (hz : ∀ i j k l, a i j = 0 → a k l = 0 → |f i j k l| ≤ p) :
    |∑ i, ∑ j, ∑ k, ∑ l, crossPair w i j k l * f i j k l| ≤
      4 * Fintype.card I * ((s : ℝ) + 1) * D ^ 2 +
      2 * (Fintype.card I : ℝ) ^ 2 * D ^ 2 * p := by
  have h1 := crossPair_support a w hs hw
  have h2 : (∑ i, ∑ j, ∑ k, ∑ l, |crossPair w i j k l| * entrySupport (a k l)) ≤
      2 * Fintype.card I * ((s : ℝ) + 1) * D ^ 2 := by
    have he (F : I → I → I → I → ℝ) : (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) =
        ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := by
      have ht := Finset.sum_comm (s := univ) (t := univ)
        (f := fun u v : I × I ↦ F u.1 u.2 v.1 v.2)
      simpa only [Fintype.sum_prod_type] using ht
    rw [he]
    convert h1 using 1
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun i _ ↦
      sum_congr rfl fun j _ ↦ by rw [crossPair_comm w hsym i j k l]
  have h3 := mul_le_mul_of_nonneg_right (crossPair_total w hw) hp
  have he (i j k l : I) : |crossPair w i j k l * f i j k l| ≤
      |crossPair w i j k l| * (entrySupport (a i j) + entrySupport (a k l) + p) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    by_cases hi : a i j = 0
    · by_cases hk : a k l = 0
      · simpa [entrySupport, hi, hk] using hz i j k l hi hk
      · simpa [entrySupport, hi, hk] using (hf i j k l).trans (le_add_of_nonneg_right hp)
    · refine (hf i j k l).trans (le_trans ?_ (le_add_of_nonneg_right hp))
      simpa [entrySupport, hi] using le_add_of_nonneg_right (a := (1 : ℝ))
        (entrySupport_nonneg (a k l))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ ↦ he i j k l)))).trans ?_)
  simp only [mul_add, sum_add_distrib]
  simp only [Finset.sum_mul] at h3
  linarith only [h1, h2, h3]

end ELU
