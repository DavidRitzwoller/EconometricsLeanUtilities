/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FiniteSums.CrossSupport
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cancellation of a linear correction in a sum over triples

Centering eliminates each of the three coordinate effects in the full
sum. A support count bounds the cost of removing correlated triples,
including all those with repeated indices.
-/

@[expose] public section
open Finset
namespace ELU

variable {I : Type*} [Fintype I] [DecidableEq I] {s : ℕ} {P Q R : ℝ}

omit [DecidableEq I] in
theorem sum_centered_triple (x a b c : I → ℝ) (hx : ∑ i, x i = 0) :
    (∑ i, ∑ j, ∑ k, (x i * x j) * (x i * x k) * (a i + b j + c k)) = 0 := by
  refine sum_eq_zero fun i _ ↦ ?_
  have he (j k : I) : (x i * x j) * (x i * x k) * (a i + b j + c k) =
      (x i ^ 2 * x j * (a i + b j)) * x k + (x i ^ 2 * x j) * (x k * c k) := by ring
  simp only [he, sum_add_distrib, ← Finset.mul_sum, hx, mul_zero, zero_add]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hx, mul_zero, zero_mul]

theorem triple_support_sum (a : I → I → ℝ)
    (hs : ∀ i, #{j | j ≠ i ∧ a i j ≠ 0} ≤ s) :
    (∑ i, ∑ j, ∑ k, (entrySupport (a i j) + entrySupport (a i k) + entrySupport (a j k))) ≤
      3 * (Fintype.card I : ℝ) ^ 2 * (s + 1) := by
  let n : ℝ := Fintype.card I
  have h : (∑ i, ∑ j, entrySupport (a i j)) ≤ n * (s + 1) := by
    simpa only [sum_const, card_univ, nsmul_eq_mul, n] using
      sum_le_sum (s := univ) fun i _ ↦ sum_entrySupport _ i (hs i)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hh := mul_le_mul_of_nonneg_left h (by unfold n; positivity : 0 ≤ n)
  unfold n at hh
  linarith only [hh]

omit [Fintype I] [DecidableEq I] in
theorem triple_support_cost (a : I → I → ℝ) (i j k : I)
    (h : ¬(a i j = 0 ∧ a i k = 0 ∧ a j k = 0)) :
    1 ≤ entrySupport (a i j) + entrySupport (a i k) + entrySupport (a j k) := by
  unfold entrySupport
  split_ifs <;> norm_num
  tauto

/-- On an unsupported triple the remainder controls the error. On
the complement use separate bounds on the term and its correction. -/
theorem sparse_triple_cancellation (a : I → I → ℝ) (f g : I → I → I → ℝ)
    (hs : ∀ i, #{j | j ≠ i ∧ a i j ≠ 0} ≤ s) (hd : ∀ i, a i i ≠ 0)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hr : 0 ≤ R)
    (hf : ∀ i j k, |f i j k| ≤ P) (hg : ∀ i j k, |g i j k| ≤ Q)
    (hz : ∑ i, ∑ j, ∑ k, g i j k = 0)
    (he : ∀ i j k, a i j = 0 → a i k = 0 → a j k = 0 → |f i j k - g i j k| ≤ R) :
    |∑ i, ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j k else 0| ≤
      3 * (Fintype.card I : ℝ) ^ 2 * (s + 1) * (P + Q) + (Fintype.card I : ℝ) ^ 3 * R := by
  let u (i j k : I) := entrySupport (a i j) + entrySupport (a i k) + entrySupport (a j k)
  let t (i j k : I) := if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j k else 0
  have h (i j k : I) : |t i j k - g i j k| ≤ u i j k * (P + Q) + R := by
    by_cases hn : a i j = 0 ∧ a i k = 0 ∧ a j k = 0
    · have hne (i j : I) (h : a i j = 0) : i ≠ j := fun hij ↦ hd i (hij ▸ h)
      rw [show t i j k = f i j k from ite_eq_left
        ⟨hne _ _ hn.1, hne _ _ hn.2.1, hne _ _ hn.2.2⟩]
      refine (he i j k hn.1 hn.2.1 hn.2.2).trans (le_add_of_nonneg_left ?_)
      exact mul_nonneg (add_nonneg (add_nonneg (entrySupport_nonneg _)
        (entrySupport_nonneg _)) (entrySupport_nonneg _)) (add_nonneg hp hq)
    have ht : |t i j k| ≤ P := by
      unfold t
      split
      · exact hf _ _ _
      · rwa [abs_zero]
    refine (abs_sub _ _).trans ((add_le_add ht (hg i j k)).trans ?_)
    exact (le_mul_of_one_le_left (add_nonneg hp hq) (triple_support_cost a i j k hn)).trans
      (le_add_of_nonneg_right hr)
  change |∑ i, ∑ j, ∑ k, t i j k| ≤ _
  rw [← sub_zero (∑ i, ∑ j, ∑ k, t i j k), ← hz]
  simp only [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ h i j k))).trans ?_)
  simp only [sum_add_distrib, ← Finset.sum_mul, sum_const, card_univ, nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (triple_support_sum a hs) (add_nonneg hp hq))
    (le_of_eq (by ring))

end ELU
