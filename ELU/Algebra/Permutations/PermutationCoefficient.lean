/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Permutations.PairedWords
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# An averaged matching coefficient in the word basis

At degree twice j the coefficient on a normalized pure tensor gives
the jth moment of the permutation sum divided by j factorial. Its norm
bound uses only the number of colors, including for a single row.
-/

@[expose] public section
open Finset Real Equiv
open scoped BigOperators
namespace ELU

theorem paired_factorial (j : ℕ) :
    √((j + j).factorial : ℝ) / j.factorial ≤ 2 ^ j := by
  have hj : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_le_iff₀ (by positivity),
    sq (2 ^ j : ℝ), ← pow_add, sq]
  have ht := Nat.mul_le_mul_right (j.factorial * j.factorial)
    (Nat.choose_le_two_pow (j + j) j)
  rw [← Nat.mul_assoc, Nat.add_choose_mul_factorial_mul_factorial] at ht
  exact_mod_cast ht

variable {R D I : Type*} [Fintype R] [Fintype D] [Fintype I] [LinearOrder R] [DecidableEq D]
  (a b : (R × D) ↪ I) (j : ℕ)

noncomputable def pairRead : WordSpace I (j + j) →ₗ[ℝ] ℝ where
  toFun u := ∑ x : ColoredWord R D j, ∑ y, coloredWeight x y * u (pairedWord a b j (x,y))
  map_add' u v := by simp only [PiLp.add_apply, mul_add, sum_add_distrib]
  map_smul' c u := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem pairRead_sq (u : WordSpace I (j + j)) :
    (pairRead a b j u) ^ 2 ≤ (2 * (Fintype.card D : ℝ)) ^ j * ‖u‖ ^ 2 := by
  have ht := weighted_word_sq u (pairedWord a b j) (fun p ↦ coloredWeight p.1 p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (coloredWeight_sq R D j) (sq_nonneg _))

theorem pairRead_pure (t : I → ℝ) :
    pairRead a b j (purePower t (j + j)) =
      (𝔼 σ, permutationPair (t ∘ a) (t ∘ b) σ ^ j) / √((j + j).factorial : ℝ) := by
  rw [← coloredWeight_eval]
  simp only [pairRead, LinearMap.coe_mk, AddHom.coe_mk, purePower,
    pairedWord_product, Function.comp_apply, ← mul_div_assoc, ← Finset.sum_div]

noncomputable def permutationCoeff : WordSpace I (j + j) →ₗ[ℝ] ℝ :=
  (√((j + j).factorial : ℝ) / j.factorial) • pairRead a b j

theorem permutationCoeff_pure (t : I → ℝ) :
    permutationCoeff a b j (purePower t (j + j)) =
      (𝔼 σ, permutationPair (t ∘ a) (t ∘ b) σ ^ j) / j.factorial := by
  have hj : 0 < ((j + j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [permutationCoeff, LinearMap.smul_apply, smul_eq_mul, pairRead_pure]
  field_simp

theorem permutationCoeff_bound (u : WordSpace I (j + j)) :
    |permutationCoeff a b j u| ≤ (√(8 * Fintype.card D)) ^ j * ‖u‖ := by
  rw [permutationCoeff, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (paired_factorial j) (abs_nonneg _)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_abs, mul_pow, pow_right_comm _ j 2, pow_right_comm _ j 2,
    Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pairRead_sq a b j u) (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← mul_pow]
  ring

end ELU
