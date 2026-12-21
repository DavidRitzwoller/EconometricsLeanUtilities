/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FiniteSums.QuadAverage
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Partitions of ordered quadruples into pairs
-/

@[expose] public section
open Finset
namespace ELU

variable {I : Type*} [Fintype I]

open scoped Classical in
/-- Restrict a fourfold sum, retaining its original denominator. -/
noncomputable def quadPart (p : I → I → I → I → Prop) (f : I → I → I → I → ℝ) : ℝ :=
  quadAverage (fun i j k l ↦ if p i j k l then f i j k l else 0)

theorem quadPart_compl (p : I → I → I → I → Prop) (f : I → I → I → I → ℝ) :
    quadPart p f + quadPart (fun i j k l ↦ ¬ p i j k l) f = quadAverage f := by
  classical
  unfold quadPart
  rw [← quadAverage_add]
  congr 1
  funext i j k l
  by_cases hp : p i j k l <;> simp [hp]

theorem quadPart_split (p q : I → I → I → I → Prop) (f : I → I → I → I → ℝ) :
    quadPart p f = quadPart (fun i j k l ↦ p i j k l ∧ q i j k l) f +
      quadPart (fun i j k l ↦ p i j k l ∧ ¬ q i j k l) f := by
  classical
  unfold quadPart
  rw [← quadAverage_add]
  congr 1
  funext i j k l
  by_cases hq : q i j k l <;> simp [hq]

theorem quadPart_congr {p q : I → I → I → I → Prop} (f : I → I → I → I → ℝ)
    (h : ∀ i j k l, p i j k l ↔ q i j k l) : quadPart p f = quadPart q f := by
  have he : p = q := by funext i j k l; exact propext (h i j k l)
  rw [he]

/-- Off-diagonal pairs with no shared index. -/
def fourDistinct (i j k l : I) : Prop :=
  i ≠ j ∧ k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l

omit [Fintype I] in
theorem fourDistinct_iff_card [DecidableEq I] (i j k l : I) :
    fourDistinct i j k l ↔ #{i,j,k,l} = 4 := by
  simp only [fourDistinct, card_insert_eq_ite, mem_insert, mem_singleton, card_singleton]
  split_ifs <;> simp_all <;> grind

/-- Equal up to reversing the order, excluding a diagonal pair. -/
def sameOffPair (i j k l : I) : Prop := i ≠ j ∧ ((k = i ∧ l = j) ∨ (k = j ∧ l = i))

/-- Two off-diagonal pairs sharing exactly one row. -/
def threeRows (i j k l : I) : Prop :=
  i ≠ j ∧ k ≠ l ∧ ¬fourDistinct i j k l ∧ ¬sameOffPair i j k l

theorem quadPart_repeated (f : I → I → I → I → ℝ) :
    quadPart (fun i j k l ↦ ¬fourDistinct i j k l) f =
      quadPart (fun i j k l ↦ i = j ∨ k = l) f + quadPart sameOffPair f +
        quadPart threeRows f := by
  classical
  unfold quadPart
  rw [← quadAverage_add, ← quadAverage_add]
  congr 1
  funext i j k l
  unfold threeRows sameOffPair fourDistinct
  split_ifs <;> grind

theorem quadPart_sameOffPair [DecidableEq I] (f : I → I → I → I → ℝ)
    (hs : ∀ i j k l, f i j k l = f i j l k) :
    quadPart sameOffPair f = (2 * ∑ i, ∑ j, if i ≠ j then f i j i j else 0) /
      (Fintype.card I : ℝ) ^ 4 := by
  classical
  have he (i j : I) : (∑ k, ∑ l, if sameOffPair i j k l then f i j k l else 0) =
      2 * (if i ≠ j then f i j i j else 0) := by
    by_cases h : i = j
    · simp [sameOffPair, h]
    have ht (k l : I) : (if sameOffPair i j k l then f i j k l else 0) =
        (if k = i then if l = j then f i j k l else 0 else 0) +
        (if k = j then if l = i then f i j k l else 0 else 0) := by
      unfold sameOffPair
      split_ifs <;> simp_all
    simp only [ht, sum_add_distrib, ← ite_sum_zero, sum_ite_eq', mem_univ, ite_true]
    simp only [h, ne_eq, not_false_eq_true, ite_true, two_mul, hs i j j i]
  unfold quadPart quadAverage
  simp_rw [he, ← mul_sum]

end ELU
