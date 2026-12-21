/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.FiniteSums.SharedPairSum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Cross weights of two ordered pairs
-/

@[expose] public section
open Finset
namespace ELU

variable {I : Type*}

/-- The four possible edges between the two pairs, including multiplicity. -/
noncomputable def quadCross (w : I → I → ℝ) (i j k l : I) : ℝ :=
  (w i k + w i l) + (w j k + w j l)

theorem quadCross_eq (w : I → I → ℝ) (i j k l : I) :
    quadCross w i j k l = ∑ p : Fin 2 × Fin 2, w (![i,j] p.1) (![k,l] p.2) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, quadCross]

theorem quadCross_add (w v : I → I → ℝ) (i j k l : I) :
    quadCross (fun i k ↦ w i k + v i k) i j k l = quadCross w i j k l + quadCross v i j k l := by
  unfold quadCross
  ring

theorem quadCross_scale (a : ℝ) (w : I → I → ℝ) (i j k l : I) :
    quadCross (fun i k ↦ a * w i k) i j k l = a * quadCross w i j k l := by
  unfold quadCross
  ring

theorem quadCross_nonneg {w : I → I → ℝ} (hw : ∀ i j, 0 ≤ w i j) (i j k l : I) :
    0 ≤ quadCross w i j k l :=
  add_nonneg (add_nonneg (hw i k) (hw i l)) (add_nonneg (hw j k) (hw j l))

variable [Fintype I]

theorem quadAverage_cross_weighted (w : I → I → ℝ) (f : I → I → I → I → ℝ)
    (hl : ∀ i j k l, f j i k l = f i j k l) (hr : ∀ i j k l, f i j l k = f i j k l) :
    quadAverage (fun i j k l ↦ f i j k l * quadCross w i j k l) =
      4 * quadAverage (fun i j k l ↦ f i j k l * w i k) := by
  have h1 := quadAverage_swap_right (fun i j k l ↦ f i j k l * w i k)
  have h2 := quadAverage_swap_left (fun i j k l ↦ f i j k l * w i k)
  have h3 := quadAverage_swap_left (fun i j k l ↦ f i j k l * w i l)
  simp only [hr] at h1
  simp only [hl] at h2 h3
  simp only [quadCross, mul_add, quadAverage_add]
  rw [h3, h2, h1]
  ring

theorem quadAverage_cross [Nonempty I] (w : I → I → ℝ) :
    quadAverage (quadCross w) = 4 * (∑ i, ∑ k, w i k) / (Fintype.card I : ℝ) ^ 2 := by
  have ht := quadAverage_cross_weighted w (fun _ _ _ _ ↦ 1) (by intros; rfl) (by intros; rfl)
  simp only [one_mul] at ht
  rw [ht]
  simp only [quadAverage, sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have h : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  field_simp

end ELU
