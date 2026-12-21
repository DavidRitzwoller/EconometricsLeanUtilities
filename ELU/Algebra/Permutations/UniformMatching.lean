/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Permutations.Matching
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# The mean partner and the centered matching form

On vectors orthogonal to constants the average adjacency matrix of
a random perfect matching acts as the scalar `-1 / (n-1)`.
-/

@[expose] public section
open Equiv Finset
open scoped BigOperators
namespace ELU

theorem matchMatrix_hermitian {R : Type*} {n : ℕ} (e : Pairing R (Fin n)) :
    (matchMatrix e).IsHermitian := by
  ext i j
  exact matchMatrix_symm e j i

variable {R I D : Type*} [Fintype R] [Fintype I] [DecidableEq R] [DecidableEq I]

theorem matchMatrix_uniform (R : Type*) [Fintype R] [DecidableEq R]
    {i j k : I} (hj : i ≠ j) (hk : i ≠ k) :
    (𝔼 e : Pairing R I, matchMatrix e i j) = 𝔼 e : Pairing R I, matchMatrix e i k := by
  apply Fintype.expect_equiv (equivCongr (.refl _) (swap j k))
  intro e
  change matchMatrix e i j = matchMatrix (e.trans (swap j k)) i k
  have h := pairPartner_trans e (swap j k) i
  rw [swap_apply_of_ne_of_ne hj hk] at h
  simp only [matchMatrix_apply, h, ← (swap j k).injective.eq_iff (a := pairPartner e i)
    (b := j), swap_apply_left]

variable [Nonempty (Pairing R I)]

theorem matchMatrix_mean (R : Type*) [Fintype R] [DecidableEq R] [Nonempty (Pairing R I)]
    (i j : I) :
    (𝔼 e : Pairing R I, matchMatrix e i j) =
      (1 / (Fintype.card I - 1 : ℝ)) - if i = j then 1 / (Fintype.card I - 1 : ℝ) else 0 := by
  by_cases hij : i = j
  · subst j
    simp [matchMatrix_diag]
  rw [ite_eq_right hij, sub_zero]
  let a := 𝔼 e : Pairing R I, matchMatrix e i j
  have hsum : 1 = ((Fintype.card I : ℝ) - 1) * a := by
    calc
      1 = 𝔼 e : Pairing R I, ∑ k, matchMatrix e i k := by simp [matchMatrix_row]
      _ = ∑ k : I, (a - if i = k then a else 0) := by
        rw [expect_sum_comm]
        refine sum_congr rfl fun k _ ↦ ?_
        by_cases hk : i = k
        · subst k
          simp [matchMatrix_diag]
        · rw [ite_eq_right hk, sub_zero, matchMatrix_uniform R hk hij]
      _ = _ := by simp [sum_sub_distrib, sub_mul]
  have hI : 1 < Fintype.card I := Fintype.one_lt_card_iff_nontrivial.mpr ⟨i, j, hij⟩
  exact (eq_div_iff (sub_pos.mpr (show (1 : ℝ) < Fintype.card I by exact_mod_cast hI)).ne').mpr
    ((mul_comm _ _).trans hsum.symm)

theorem pairPartner_center_mean (R : Type*) [Fintype R] [DecidableEq R] [Nonempty (Pairing R I)]
    (f : I → ℝ) (hf : ∑ i, f i = 0) (i : I) :
    (𝔼 e : Pairing R I, f (pairPartner e i)) = -f i / (Fintype.card I - 1) := by
  simp_rw [← matchMatrix_mul _ i f]
  rw [expect_sum_comm]
  simp only [← expect_mul, matchMatrix_mean, sub_mul, ite_mul, zero_mul, sum_sub_distrib,
    ← mul_sum, hf, mul_zero, Fintype.sum_ite_eq]
  ring

section Form
variable [Fintype D]

noncomputable def matchForm (e : Pairing R I) (t : D × I → ℝ) : ℝ :=
  ∑ z : R × D, t (z.2, e (.inl z.1)) * t (z.2, e (.inr z.1))

omit [DecidableEq I] [DecidableEq R] [Nonempty (Pairing R I)] in
theorem twice_matchForm (e : Pairing R I) (t : D × I → ℝ) :
    2 * matchForm e t = ∑ d, ∑ i, t (d, i) * t (d, pairPartner e i) := by
  rw [matchForm, Fintype.sum_prod_type, sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [← Equiv.sum_comp e (fun i ↦ t (d, i) * t (d, pairPartner e i)), Fintype.sum_sum_type,
    two_mul]
  simp only [pairPartner_left, pairPartner_right, mul_comm (t (d, e (.inr _)))]

theorem matchForm_center_mean (R : Type*) [Fintype R] [DecidableEq R] [Nonempty (Pairing R I)]
    (t : D × I → ℝ) (ht : ∀ d, ∑ i, t (d, i) = 0) :
    (𝔼 e : Pairing R I, matchForm e t) =
      -(∑ x, t x ^ 2) / (2 * (Fintype.card I - 1)) := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [mul_expect, Fintype.sum_prod_type]
  simp only [twice_matchForm, expect_sum_comm, ← mul_expect,
    pairPartner_center_mean R (fun i ↦ t (_, i)) (ht _) _, ← mul_div_assoc, mul_neg, ← sq,
    ← sum_div, sum_neg_distrib]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

end Form
end ELU
