/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Push

/-!
# Squared weights of a uniform finite group action

The matrix of transition probabilities averages over a group.
Its squared Frobenius norm is at most the size of any finite set of
codes that distinguish orbits. A code need not be constant on an orbit.
-/

@[expose] public section
open Finset
open scoped BigOperators
namespace ELU

variable {G W C : Type*} [Fintype G] [Group G] [Fintype W] [DecidableEq W]
  (a : G → W → W)

/-- Probability that a uniform group element takes x to y. -/
noncomputable def orbitWeight (x y : W) : ℝ := 𝔼 g, if a g x = y then (1 : ℝ) else 0

omit [Group G] [Fintype W] in
theorem orbitWeight_nonneg (x y : W) : 0 ≤ orbitWeight a x y :=
  expect_nonneg fun _ _ ↦ by split <;> simp

omit [Group G] in
theorem orbitWeight_apply (x : W) (f : W → ℝ) :
    ∑ y, orbitWeight a x y * f y = 𝔼 g, f (a g x) := by
  simp only [orbitWeight, expect_mul, ← expect_sum_comm, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true]

theorem orbitWeight_sum (x : W) : ∑ y, orbitWeight a x y = 1 := by
  simpa using orbitWeight_apply a x (fun _ ↦ 1)

variable (hm : ∀ g h x, a (g * h) x = a g (a h x))

omit [Fintype W] in
include hm in
theorem orbitWeight_move (h : G) (x y : W) : orbitWeight a (a h x) y = orbitWeight a x y := by
  unfold orbitWeight
  refine Fintype.expect_equiv (Equiv.mulRight h) _ _ fun g ↦ ?_
  rw [← hm]
  rfl

include hm in
theorem orbitWeight_row_sq (hi : ∀ g, Function.Injective (a g)) (x : W) :
    ∑ y, orbitWeight a x y ^ 2 = orbitWeight a x x := by
  have he (g : G) : orbitWeight a x x = orbitWeight a x (a g x) := by
    unfold orbitWeight
    refine Fintype.expect_equiv (Equiv.mulLeft g) _ _ fun h ↦ ?_
    change (if a h x = x then (1 : ℝ) else 0) = (if a (g * h) x = a g x then 1 else 0)
    simp only [hm, (hi g).eq_iff]
  simp only [sq]
  rw [orbitWeight_apply]
  simp only [← he, Fintype.expect_const]

include hm in
theorem orbitWeight_sq_le [Fintype C] (hi : ∀ g, Function.Injective (a g)) (code : W → C)
    (hc : ∀ x y, code x = code y → ∃ g, a g x = y) :
    ∑ x, ∑ y, orbitWeight a x y ^ 2 ≤ Fintype.card C := by
  classical
  simp only [orbitWeight_row_sq a hm hi]
  rw [← Finset.sum_fiberwise univ code]
  refine (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun c _ ↦ ?_).trans_eq (by simp)
  by_cases h : ∃ x, code x = c
  · obtain ⟨x,hx⟩ := h
    have he (y : W) (hy : y ∈ univ.filter (fun i ↦ code i = c)) :
        orbitWeight a y y = orbitWeight a x y := by
      obtain ⟨g,hg⟩ := hc x y (hx.trans (mem_filter.mp hy).2.symm)
      exact hg ▸ orbitWeight_move a hm g x y
    rw [sum_congr rfl he]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y _ _ ↦
      orbitWeight_nonneg a x y)).trans_eq (orbitWeight_sum a x)
  · push Not at h
    simp [h]

end ELU
