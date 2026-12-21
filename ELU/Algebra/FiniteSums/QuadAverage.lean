/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Normalization and bounds for sums over four ordered coordinates
-/

@[expose] public section
open Finset
namespace ELU

variable {I : Type*} [Fintype I] {C : ℝ}

/-- The average over all ordered quadruples, including coincidences. -/
noncomputable def quadAverage (f : I → I → I → I → ℝ) : ℝ :=
  (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) / (Fintype.card I : ℝ) ^ 4

theorem quadAverage_add (f g : I → I → I → I → ℝ) :
    quadAverage (fun i j k l ↦ f i j k l + g i j k l) = quadAverage f + quadAverage g := by
  simp only [quadAverage, sum_add_distrib, add_div]

theorem quadAverage_sub (f g : I → I → I → I → ℝ) :
    quadAverage (fun i j k l ↦ f i j k l - g i j k l) = quadAverage f - quadAverage g := by
  simp only [quadAverage, sum_sub_distrib, sub_div]

theorem abs_quadAverage_le {f : I → I → I → I → ℝ} {g : I → I → I → I → ℝ}
    (h : ∀ i j k l, |f i j k l| ≤ g i j k l) : |quadAverage f| ≤ quadAverage g := by
  unfold quadAverage
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card I : ℝ) ^ 4)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ ↦ h i j k l))))

theorem quadAverage_const [Nonempty I] (C : ℝ) :
    quadAverage (fun _ _ _ _ : I ↦ C) = C := by
  have h : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  simp only [quadAverage, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem abs_quadAverage_uniform [Nonempty I] {f : I → I → I → I → ℝ}
    (h : ∀ i j k l, |f i j k l| ≤ C) : |quadAverage f| ≤ C :=
  (abs_quadAverage_le (g := fun _ _ _ _ ↦ C) h).trans_eq (quadAverage_const _)

end ELU
