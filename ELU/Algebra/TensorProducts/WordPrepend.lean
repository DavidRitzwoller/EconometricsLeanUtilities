/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.TensorProducts.MatrixBoundSum
public import ELU.Algebra.TensorProducts.WordOperator
import Mathlib.Tactic.Ring

/-!
# Tensoring an operator in the first slot of a word
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I J K : Type*} {m : ℕ} {S T : Matrix I J ℝ}
  {A B : Matrix (Fin m → I) (Fin m → J) ℝ} {r s : ℝ}

/-- Tensor product in the order of the letters of a word. -/
noncomputable def wordPrepend (S : Matrix I J ℝ) (A : Matrix (Fin m → I) (Fin m → J) ℝ) :
    Matrix (Fin (m + 1) → I) (Fin (m + 1) → J) ℝ :=
  Matrix.of fun u v ↦ S (u 0) (v 0) * A (fun i ↦ u i.succ) (fun j ↦ v j.succ)

/-- Tensor power before conversion to a continuous operator. -/
noncomputable abbrev wordPower (S : Matrix I J ℝ) (m : ℕ) :=
  wordMatrix (fun _ : Fin m ↦ S)

theorem wordPower_succ (S : Matrix I J ℝ) (m : ℕ) :
    wordPower S (m + 1) = wordPrepend S (wordPower S m) := by
  ext u v
  exact Fin.prod_univ_succ _

theorem wordPrepend_sub (S : Matrix I J ℝ) (A B : Matrix (Fin m → I) (Fin m → J) ℝ) :
    wordPrepend S (A - B) = wordPrepend S A - wordPrepend S B := by
  ext u v
  simp [wordPrepend, mul_sub]

theorem wordPrepend_sum (t : Finset K) (U : K → Matrix I J ℝ)
    (A : Matrix (Fin m → I) (Fin m → J) ℝ) :
    wordPrepend (∑ k ∈ t, U k) A = ∑ k ∈ t, wordPrepend (U k) A := by
  ext u v
  simp only [wordPrepend, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]

theorem wordPower_sub_succ (S T : Matrix I J ℝ) (m : ℕ) :
    wordPower S (m + 1) - wordPower T (m + 1) =
      wordPrepend (S - T) (wordPower S m) + wordPrepend T (wordPower S m - wordPower T m) := by
  rw [wordPower_succ, wordPower_succ]
  ext u v
  simp only [wordPrepend, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply]
  ring

variable [Fintype I] [Fintype J]

omit [Fintype I] in
theorem wordPrepend_mulVec (S : Matrix I J ℝ) (A : Matrix (Fin m → I) (Fin m → J) ℝ)
    (x : (Fin (m + 1) → J) → ℝ) (i : I) (w : Fin m → I) :
    (wordPrepend S A *ᵥ x) (Fin.cons i w) =
      (S *ᵥ fun j ↦ (A *ᵥ fun v ↦ x (Fin.cons j v)) w) i := by
  rw [Matrix.mulVec, dotProduct, sum_words_succ]
  simp only [wordPrepend, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.cons_zero,
    Fin.cons_succ, Finset.mul_sum, mul_assoc]

theorem EuclideanBound.prepend (hs : EuclideanBound S r) (ha : EuclideanBound A s) :
    EuclideanBound (wordPrepend S A) (r * s) := by
  intro x
  let y (j : J) (v : Fin m → J) := x (Fin.cons j v)
  let z (w : Fin m → I) (j : J) := (A *ᵥ y j) w
  have hu : ∑ w, ∑ j, z w j ^ 2 ≤ s ^ 2 * ∑ j, ∑ v, y j v ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact sum_le_sum fun j _ ↦ ha (y j)
  rw [sum_words_succ, sum_words_succ, Finset.sum_comm, mul_pow, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
  rw [Finset.mul_sum]
  simp only [wordPrepend_mulVec]
  exact sum_le_sum fun w _ ↦ hs (z w)

theorem EuclideanBound.wordPower (hs : EuclideanBound S r) (m : ℕ) :
    EuclideanBound (ELU.wordPower S m) (r ^ m) := by
  simpa only [Finset.prod_const, card_univ, Fintype.card_fin] using
    wordMatrix_bound (fun _ : Fin m ↦ S) (fun _ ↦ r) (fun _ ↦ hs)

end ELU
