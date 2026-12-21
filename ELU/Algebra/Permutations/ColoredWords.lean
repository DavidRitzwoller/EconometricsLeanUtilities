/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Permutations.OrbitWeights
public import ELU.Algebra.Permutations.RunEnds
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Prod

/-!
# Averaging words over row labels and positions

For each position keep the color of its letter. Sorting the rows leaves
only the ends of the runs and the colors in sorted order. The resulting
bound is independent of the number of rows.
-/

@[expose] public section
open Equiv Finset
namespace ELU

variable {R D : Type*} {j : ℕ}

abbrev ColoredWord (R D : Type*) (j : ℕ) := Fin j → R × D

def wordMove (g : Perm R × Perm (Fin j)) (w : ColoredWord R D j) : ColoredWord R D j :=
  fun i ↦ (g.1 (w (g.2.symm i)).1, (w (g.2.symm i)).2)

theorem wordMove_mul (g h : Perm R × Perm (Fin j)) (w : ColoredWord R D j) :
    wordMove (g * h) w = wordMove g (wordMove h w) := rfl

theorem wordMove_injective (g : Perm R × Perm (Fin j)) :
    Function.Injective (wordMove (D := D) g) := by
  intro x y h
  have he := congrArg (wordMove g⁻¹) h
  rw [← wordMove_mul, ← wordMove_mul, inv_mul_cancel] at he
  exact he

variable [LinearOrder R]

noncomputable def wordSort (x : ColoredWord R D j) := Tuple.sort (fun i ↦ (x i).1)

noncomputable def wordCode (x : ColoredWord R D j) : Set (Fin j) × (Fin j → D) :=
  (runEnds (fun i ↦ (x (wordSort x i)).1), fun i ↦ (x (wordSort x i)).2)

theorem wordCode_orbit (x y : ColoredWord R D j) (h : wordCode x = wordCode y) :
    ∃ g, wordMove g x = y := by
  have hx : Monotone (fun i ↦ (x (wordSort x i)).1) :=
    Tuple.monotone_sort (fun i ↦ (x i).1)
  have hy : Monotone (fun i ↦ (y (wordSort y i)).1) :=
    Tuple.monotone_sort (fun i ↦ (y i).1)
  obtain ⟨σ,hσ⟩ := perm_of_runEnds hx hy (congrArg Prod.fst h)
  let τ := (wordSort x).symm.trans (wordSort y)
  refine ⟨(σ,τ), ?_⟩
  funext k
  obtain ⟨i,rfl⟩ := (wordSort y).surjective k
  have ht : τ.symm (wordSort y i) = wordSort x i := by simp [τ]
  change (σ (x (τ.symm (wordSort y i))).1, (x (τ.symm (wordSort y i))).2) = y (wordSort y i)
  rw [ht]
  exact Prod.ext (hσ i) (congrFun (congrArg Prod.snd h) i)

variable [Fintype R] [Fintype D] [DecidableEq D]

noncomputable def coloredWeight (x y : ColoredWord R D j) := orbitWeight wordMove x y

theorem coloredWeight_sq (R D : Type*) [LinearOrder R] [Fintype R] [Fintype D] [DecidableEq D]
    (j : ℕ) :
    ∑ x : ColoredWord R D j, ∑ y, coloredWeight x y ^ 2 ≤ (2 * (Fintype.card D : ℝ)) ^ j := by
  refine (orbitWeight_sq_le wordMove wordMove_mul wordMove_injective wordCode
    (fun x y ↦ wordCode_orbit x y) (W := ColoredWord R D j)).trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_set, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, mul_pow]

end ELU
