/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.TensorProducts.WordInteraction
import Mathlib.Tactic.Ring

/-!
# Inserting a single matrix into a tensor power

The matrices to the two sides of an insertion can differ. Summing over
its positions gives an exact finite difference when the inserted matrix
is the difference of the two matrices.
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I J K : Type*} {m : ℕ}

noncomputable def wordInsertion (S T D : Matrix I J ℝ) :
    (n : ℕ) → Matrix (Fin (n + 1) → I) (Fin (n + 1) → J) ℝ
  | 0 => wordPrepend D (wordPower S 0)
  | n + 1 => wordPrepend D (wordPower S (n + 1)) + wordPrepend T (wordInsertion S T D n)

theorem wordInsertion_change (S T : Matrix I J ℝ) (n : ℕ) :
    wordInsertion S T (S - T) n = wordPower S (n + 1) - wordPower T (n + 1) := by
  induction n with
  | zero =>
    rw [wordPower_sub_succ, wordInsertion, show wordPower S 0 = wordPower T 0 by
      ext u v; simp [wordPower, wordMatrix], sub_self, show wordPrepend T
      (0 : Matrix (Fin 0 → I) (Fin 0 → J) ℝ) = 0 by ext; simp [wordPrepend], add_zero]
  | succ n ih => rw [wordInsertion, ih, wordPower_sub_succ S T (n + 1)]

theorem wordPrepend_sum_right (s : Finset K) (S : Matrix I J ℝ)
    (T : K → Matrix (Fin m → I) (Fin m → J) ℝ) :
    wordPrepend S (∑ k ∈ s, T k) = ∑ k ∈ s, wordPrepend S (T k) := by
  ext u v
  simp only [wordPrepend, Matrix.of_apply, Matrix.sum_apply, Finset.mul_sum]

theorem wordInsertion_sum (s : Finset K) (S T : Matrix I J ℝ) (D : K → Matrix I J ℝ) (n : ℕ) :
    wordInsertion S T (∑ k ∈ s, D k) n = ∑ k ∈ s, wordInsertion S T (D k) n := by
  induction n with
  | zero => simp only [wordInsertion, wordPrepend_sum]
  | succ n ih =>
    simp only [wordInsertion, ih, wordPrepend_sum, wordPrepend_sum_right, sum_add_distrib]

theorem wordPower_smul (a : ℝ) (S : Matrix I J ℝ) (n : ℕ) :
    wordPower (a • S) n = a ^ n • wordPower S n := by
  ext u v
  simp [wordPower, wordMatrix, prod_mul_distrib]

theorem wordInsertion_smul (a b : ℝ) (S T D : Matrix I J ℝ) (n : ℕ) :
    wordInsertion (a • S) (a • T) (b • D) n = (a ^ n * b) • wordInsertion S T D n := by
  induction n with
  | zero =>
    rw [wordInsertion, wordInsertion, wordPower_smul]
    ext u v
    simp [wordPrepend, mul_assoc]
  | succ n ih =>
    rw [wordInsertion, wordInsertion, ih, wordPower_smul]
    ext u v
    simp only [wordPrepend, Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      pow_succ]
    ring

variable [Fintype I] [Fintype J] {S T D : Matrix I J ℝ} {r e : ℝ}

theorem wordInsertion_bound (hr : 0 ≤ r) (hs : EuclideanBound S r) (ht : EuclideanBound T r)
    (he : 0 ≤ e) (hd : EuclideanBound D e) (m : ℕ) :
    EuclideanBound (wordInsertion S T D m) ((m + 1 : ℝ) * r ^ m * e) := by
  induction m with
  | zero =>
    rw [wordInsertion]
    simpa only [Nat.cast_zero, zero_add, pow_zero, mul_one, one_mul] using
      hd.prepend (hs.wordPower 0)
  | succ m ih =>
    rw [wordInsertion]
    convert (hd.prepend (hs.wordPower (m + 1))).add (ht.prepend ih)
      (by positivity) (by positivity) using 1
    rw [Nat.cast_succ, pow_succ]
    ring

end ELU
