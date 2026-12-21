/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# Perfect matchings from a uniform vertex labeling

Use a row for each edge. An equivalence labels its left and right
endpoints. A uniform labeling makes the partner of a fixed vertex
uniform over all the other vertices.
-/

@[expose] public section
open Finset Equiv
open scoped BigOperators
namespace ELU

abbrev Pairing (R I : Type*) := R ⊕ R ≃ I

variable {R I : Type*} (e : Pairing R I)

def pairPartner : Perm I := (e.symm.trans (sumComm R R)).trans e

theorem pairPartner_left (r : R) : pairPartner e (e (.inl r)) = e (.inr r) := by
  simp [pairPartner]

theorem pairPartner_right (r : R) : pairPartner e (e (.inr r)) = e (.inl r) := by
  simp [pairPartner]

theorem pairPartner_involutive : Function.Involutive (pairPartner e) := by
  intro i
  obtain ⟨r, rfl⟩ := e.surjective i
  cases r <;> simp only [pairPartner_left, pairPartner_right]

theorem pairPartner_ne (i : I) : pairPartner e i ≠ i := by
  obtain ⟨r, rfl⟩ := e.surjective i
  cases r <;> simp [pairPartner_left, pairPartner_right]

theorem pairPartner_trans (σ : Perm I) (i : I) :
    pairPartner (e.trans σ) (σ i) = σ (pairPartner e i) := by
  simp [pairPartner]

theorem pairPartner_bound [Fintype I] (f : I → ℝ) :
    |∑ i, f i * f (pairPartner e i)| ≤ ∑ i, (f i) ^ 2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∑ i, |f i * f (pairPartner e i)| ≤
      ∑ i, ((f i) ^ 2 + (f (pairPartner e i)) ^ 2) / 2 := by
    apply sum_le_sum
    intro i _
    rw [abs_le]
    constructor
    · linarith [sq_nonneg (f i + f (pairPartner e i))]
    · linarith [sq_nonneg (f i - f (pairPartner e i))]
  rw [← sum_div, sum_add_distrib, Equiv.sum_comp (pairPartner e) (fun i ↦ (f i) ^ 2)] at h
  linarith

variable [DecidableEq I]

noncomputable def matchMatrix : Matrix I I ℝ := .of fun i k ↦
  if pairPartner e i = k then 1 else 0

theorem matchMatrix_apply (i k : I) :
    matchMatrix e i k = if pairPartner e i = k then 1 else 0 := rfl

theorem matchMatrix_diag (i : I) : matchMatrix e i i = 0 := ite_eq_right (pairPartner_ne e i)

theorem matchMatrix_symm (i k : I) : matchMatrix e i k = matchMatrix e k i := by
  simp only [matchMatrix_apply, (pairPartner_involutive e).eq_iff, eq_comm (a := i)]

theorem matchMatrix_row [Fintype I] (i : I) : ∑ k, matchMatrix e i k = 1 := by
  simp [matchMatrix_apply]

theorem matchMatrix_mul [Fintype I] (i : I) (f : I → ℝ) :
    ∑ k, matchMatrix e i k * f k = f (pairPartner e i) := by
  simp [matchMatrix_apply, ite_mul]

end ELU
