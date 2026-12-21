/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Permutations.ColoredWords
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Powers of a permutation sum

Rearranging the right letters preserves the product. The two
independent permutations therefore give the same average as a
uniform permutation of the rows alone.
-/

@[expose] public section
open Finset Equiv
open scoped BigOperators
namespace ELU

variable {R D : Type*} [Fintype R] [Fintype D] [LinearOrder R] [DecidableEq D]

noncomputable def permutationPair (a b : R × D → ℝ) (σ : Perm R) : ℝ :=
  ∑ z : R × D, a z * b (σ z.1, z.2)

omit [LinearOrder R] [DecidableEq D] in
theorem permutationPair_pow (a b : R × D → ℝ) (j : ℕ) (σ : Perm R) (τ : Perm (Fin j)) :
    ∑ w : ColoredWord R D j, (∏ i, a (w i)) * ∏ i, b (wordMove (σ,τ) w i) =
      permutationPair a b σ ^ j := by
  have he : ∑ w : ColoredWord R D j, (∏ i, a (w i) * b (σ (w i).1, (w i).2)) =
      permutationPair a b σ ^ j := by
    rw [← Fintype.prod_sum (fun _ : Fin j ↦ fun z : R × D ↦ a z * b (σ z.1, z.2))]
    simp [permutationPair]
  rw [← he]
  apply sum_congr rfl
  intro w _
  rw [prod_mul_distrib]
  exact congrArg ((∏ i, a (w i)) * ·) (τ.symm.prod_comp (fun i ↦ b (σ (w i).1, (w i).2)))

theorem coloredWeight_eval (a b : R × D → ℝ) (j : ℕ) :
    ∑ w : ColoredWord R D j, ∑ v, coloredWeight w v * ((∏ i, a (w i)) * ∏ i, b (v i)) =
      𝔼 σ, permutationPair a b σ ^ j := by
  simp only [coloredWeight, orbitWeight_apply, ← expect_sum_comm]
  rw [← univ_product_univ, expect_product]
  simp only [permutationPair_pow, Fintype.expect_const]

end ELU
