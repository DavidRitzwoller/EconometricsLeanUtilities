/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Permutations.PermutationPower
public import ELU.Algebra.TensorProducts.ExponentialTensor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Reading paired words in tensor coordinates

Two embeddings of the letters suffice. The two ranges may overlap
because the first and last blocks of positions are separate.
-/

@[expose] public section
open Finset
namespace ELU

variable {A B I : Type*} {j : ℕ}

/-- Restriction to any injectively indexed collection of coordinates. -/
theorem word_subsum [Fintype I] [Fintype A] (u : WordSpace I j) (e : A ↪ (Fin j → I)) :
    ∑ x, u (e x) ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have ht := sum_le_sum_of_subset_of_nonneg (f := fun v ↦ u v ^ 2)
    (subset_univ (univ.map e)) (fun _ _ _ ↦ sq_nonneg _)
  rwa [sum_map] at ht

/-- Cauchy–Schwarz in a subset of the word basis. -/
theorem weighted_word_sq [Fintype I] [Fintype A] (u : WordSpace I j)
    (e : A ↪ (Fin j → I)) (w : A → ℝ) :
    (∑ x, w x * u (e x)) ^ 2 ≤ (∑ x, w x ^ 2) * ‖u‖ ^ 2 :=
  (sum_mul_sq_le_sq_mul_sq _ w _).trans (mul_le_mul_of_nonneg_left (word_subsum u e)
    (sum_nonneg fun _ _ ↦ sq_nonneg _))

def pairedWord (a : A ↪ I) (b : B ↪ I) (j : ℕ) :
    ((Fin j → A) × (Fin j → B)) ↪ (Fin (j + j) → I) where
  toFun p := Fin.append (a ∘ p.1) (b ∘ p.2)
  inj' := by
    intro x y h
    refine Prod.ext (funext fun i ↦ a.injective ?_) (funext fun i ↦ b.injective ?_)
    · simpa only [Fin.append_left, Function.comp_apply] using congrFun h (Fin.castAdd j i)
    · simpa only [Fin.append_right, Function.comp_apply] using congrFun h (Fin.natAdd j i)

theorem pairedWord_product (a : A ↪ I) (b : B ↪ I) (x : Fin j → A) (y : Fin j → B) (t : I → ℝ) :
    ∏ i, t (pairedWord a b j (x,y) i) = (∏ i, t (a (x i))) * ∏ i, t (b (y i)) := by
  change ∏ i, t (Fin.append (a ∘ x) (b ∘ y) i) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Function.comp_apply]

end ELU
