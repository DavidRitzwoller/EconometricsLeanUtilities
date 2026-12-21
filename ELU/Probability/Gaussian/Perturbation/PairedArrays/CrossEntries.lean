/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.SpectralLower
public import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entrywise decomposition of a cross matrix
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I J : Type*} [Fintype I] [Fintype J] {R T : Matrix I J ℝ} {r : ℝ}

/-- Sum of the absolute entries, counting their positions. -/
noncomputable def crossSize (R : Matrix I J ℝ) : ℝ := ∑ a : I × J, |R a.1 a.2|

/-- Ordered products of absolute entries at distinct positions. -/
noncomputable def crossInteraction (R : Matrix I J ℝ) : ℝ :=
  ∑ a : I × J, |R a.1 a.2| * (crossSize R - |R a.1 a.2|)

theorem crossSize_nonneg (R : Matrix I J ℝ) : 0 ≤ crossSize R :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem crossSize_apply (R : Matrix I J ℝ) (i : I) (j : J) : |R i j| ≤ crossSize R :=
  single_le_sum (f := fun a : I × J ↦ |R a.1 a.2|) (fun _ _ ↦ abs_nonneg _) (mem_univ (i,j))

theorem crossInteraction_nonneg (R : Matrix I J ℝ) : 0 ≤ crossInteraction R :=
  sum_nonneg fun a _ ↦ mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (crossSize_apply R a.1 a.2))

theorem crossSize_of_entry (he : ∀ i j, |R i j| ≤ r) :
    crossSize R ≤ (Fintype.card (I × J) : ℝ) * r := by
  simpa only [crossSize, sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := univ) fun a : I × J ↦ fun _ ↦ he a.1 a.2

theorem crossSize_add_bound : crossSize R ≤ crossSize T + crossSize (R - T) := by
  unfold crossSize
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  rw [Matrix.sub_apply]
  have h := abs_add_le (T a.1 a.2) (R a.1 a.2 - T a.1 a.2)
  rwa [add_comm, sub_add_cancel] at h

theorem crossSize_bound (R : Matrix I J ℝ) : EuclideanBound R (crossSize R) := by
  have h := sum_sq_le_sq_sum_of_nonneg (s := univ)
    (fun a _ ↦ abs_nonneg (R (a : I × J).1 a.2))
  simp only [sq_abs] at h
  apply euclideanBound_of_sum_sq
  rw [Fintype.sum_prod_type] at h
  exact h

variable [DecidableEq I] [DecidableEq J]

omit [Fintype I] [Fintype J] in
theorem single_sub_single (i : I) (j : J) (x y : ℝ) :
    Matrix.single i j x - Matrix.single i j y = Matrix.single i j (x - y) := by
  rw [sub_eq_iff_eq_add, ← Matrix.single_add, sub_add_cancel]

theorem single_euclideanBound (i : I) (j : J) (x : ℝ) :
    EuclideanBound (Matrix.single i j x) |x| := by
  apply euclideanBound_of_sum_sq
  simp only [Matrix.single_apply, ite_and, ite_pow, zero_pow (by decide : 2 ≠ 0),
    sum_ite_irrel, sum_ite_eq, mem_univ, ite_true, sum_const_zero, sq_abs]
  exact le_rfl

theorem cross_entry_sum (R : Matrix I J ℝ) :
    R = ∑ a : I × J, Matrix.single a.1 a.2 (R a.1 a.2) := by
  rw [Fintype.sum_prod_type]
  exact matrix_eq_sum_single _

theorem crossInteraction_eq (R : Matrix I J ℝ) :
    crossInteraction R =
      ∑ a : I × J, ∑ b : I × J, if a = b then 0 else |R a.1 a.2| * |R b.1 b.2| := by
  refine sum_congr rfl fun a _ ↦ ?_
  rw [crossSize, ← sum_erase_eq_sub (mem_univ a), Finset.mul_sum]
  rw [← add_sum_erase _ _ (mem_univ a), ite_eq_left rfl, zero_add]
  exact sum_congr rfl fun b hb ↦ (ite_eq_right (Ne.symm (mem_erase.mp hb).1)).symm

end ELU
