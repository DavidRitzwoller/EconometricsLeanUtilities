/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Exchanging one coordinate with a fresh draw
-/

@[expose] public section
open Finset Function
open scoped BigOperators
namespace ELU

variable {J E : Type*} [DecidableEq J]

def swapCoordinate (i : J) : Equiv.Perm ((J → E) × E) where
  toFun p := (update p.1 i p.2, p.1 i)
  invFun p := (update p.1 i p.2, p.1 i)
  left_inv := by rintro ⟨v, e⟩; simp
  right_inv := by rintro ⟨v, e⟩; simp

variable [Fintype J]

theorem swapCoordinate_weight (w v : J → E → ℝ) (i : J) (h : ∀ j, j ≠ i → w j = v j)
    (x : J → E) (e : E) :
    (∏ j, w j (x j)) * v i e =
      (∏ j, v j (update x i e j)) * w i (x i) := by
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ
    (fun j ↦ v j (update x i e j)) (mem_univ i), update_self]
  have he : (∏ j ∈ univ.erase i, w j (x j)) = ∏ j ∈ univ.erase i, v j (update x i e j) := by
    refine prod_congr rfl fun j hj ↦ ?_
    have hn := (mem_erase.mp hj).1
    rw [update_of_ne hn, h j hn]
  rw [he]
  ring

variable [Fintype E]

theorem expect_update [Nonempty E] (i : J) (f : (J → E) → ℝ) :
    (𝔼 v, 𝔼 e, f (update v i e)) = 𝔼 v, f v := by
  have h := Fintype.expect_equiv (swapCoordinate (E := E) i)
    (fun p ↦ f (update p.1 i p.2)) (fun p ↦ f p.1) (fun _ ↦ rfl)
  simpa only [← univ_product_univ, expect_product, Fintype.expect_const] using h

theorem swapCoordinate_sum (w v : J → E → ℝ) (i : J) (h : ∀ j, j ≠ i → w j = v j)
    (f : (J → E) → ℝ) :
    (∑ x : J → E, ∑ e, (∏ j, w j (x j)) * (v i e * f (update x i e))) =
      ∑ x : J → E, ∑ e, (∏ j, v j (x j)) * (w i e * f x) := by
  let g (p : (J → E) × E) := (∏ j, w j (p.1 j)) * (v i p.2 * f (update p.1 i p.2))
  let k (p : (J → E) × E) := (∏ j, v j (p.1 j)) * (w i p.2 * f p.1)
  have he : ∑ p, g p = ∑ p, k p := by
    apply Fintype.sum_equiv (swapCoordinate i)
    rintro ⟨x, e⟩
    change (∏ j, w j (x j)) * (v i e * f (update x i e)) =
      (∏ j, v j (update x i e j)) * (w i (x i) * f (update x i e))
    rw [← mul_assoc, swapCoordinate_weight w v i h, mul_assoc]
  rwa [Fintype.sum_prod_type, Fintype.sum_prod_type k] at he

end ELU
