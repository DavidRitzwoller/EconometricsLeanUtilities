/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.TensorProducts.ExponentialTensor
public import ELU.Algebra.TensorProducts.MatrixContraction
import Mathlib.Tactic.Ring

/-!
# Tensor products of rectangular operators
-/

@[expose] public section
open Matrix Finset
open scoped RealInnerProductSpace
namespace ELU

variable {I J : Type*} [Fintype I] [Fintype J] {m : ℕ}

/-- Matrix of a tensor product with possibly different operators in
each slot. This convention also covers the tensor of order zero. -/
noncomputable def wordMatrix (S : Fin m → Matrix I J ℝ) :
    Matrix (Fin m → I) (Fin m → J) ℝ := Matrix.of fun u v ↦ ∏ k, S k (u k) (v k)

theorem sum_words_succ (f : (Fin (m + 1) → I) → ℝ) :
    ∑ u, f u = ∑ i, ∑ w : Fin m → I, f (Fin.cons i w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) ↦ I)) f, Fintype.sum_prod_type]
  rfl

omit [Fintype I] in
theorem wordMatrix_cons (S : Fin (m + 1) → Matrix I J ℝ)
    (x : (Fin (m + 1) → J) → ℝ) (i : I) (w : Fin m → I) :
    (wordMatrix S *ᵥ x) (Fin.cons i w) =
      (S 0 *ᵥ fun j ↦ (wordMatrix (fun k : Fin m ↦ S k.succ) *ᵥ
        fun v ↦ x (Fin.cons j v)) w) i := by
  rw [Matrix.mulVec, dotProduct, sum_words_succ]
  simp only [wordMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Finset.mul_sum, mul_assoc]

/-- Repeatedly apply the coordinate bound, with the other letters fixed. -/
theorem wordMatrix_bound (S : Fin m → Matrix I J ℝ) (r : Fin m → ℝ)
    (h : ∀ k, EuclideanBound (S k) (r k)) :
    EuclideanBound (wordMatrix S) (∏ k, r k) := by
  induction m with
  | zero =>
    intro x
    simp [wordMatrix, Matrix.mulVec, dotProduct]
  | succ m ih =>
    intro x
    let T := wordMatrix fun k : Fin m ↦ S k.succ
    let y (j : J) (v : Fin m → J) := x (Fin.cons j v)
    let z (w : Fin m → I) (j : J) := (T *ᵥ y j) w
    have ht := ih (fun k ↦ S k.succ) (fun k ↦ r k.succ) (fun k ↦ h _)
    have hu : ∑ w, ∑ j, z w j ^ 2 ≤
        (∏ k : Fin m, r k.succ) ^ 2 * ∑ j, ∑ v, y j v ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact sum_le_sum fun j _ ↦ ht (y j)
    rw [sum_words_succ, sum_words_succ, Finset.sum_comm, Fin.prod_univ_succ,
      mul_pow, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
    rw [Finset.mul_sum]
    simp only [wordMatrix_cons]
    exact sum_le_sum fun w _ ↦ h 0 (z w)

/-- Transfer on pure powers recovers the action on all linear coefficients. -/
theorem wordMatrix_purePower (S : Matrix I J ℝ) (t : J → ℝ) (m : ℕ) :
    coordinateOperator (wordMatrix (fun _ : Fin m ↦ S)) (purePower t m) =
      purePower (S *ᵥ t) m := by
  ext u
  rw [coordinateOperator_apply]
  simp only [wordMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, purePower, PiLp.toLp_apply,
    ← mul_div_assoc, ← Finset.sum_div]
  rw [Fintype.prod_sum (fun k (j : J) ↦ S (u k) j * t j)]
  simp only [Finset.prod_mul_distrib]

theorem tensorPower_bound {S : Matrix I J ℝ} {r : ℝ} (h : EuclideanBound S r)
    (hr : 0 ≤ r) (m : ℕ) (x : WordSpace J m) :
    ‖coordinateOperator (wordMatrix (fun _ : Fin m ↦ S)) x‖ ≤ r ^ m * ‖x‖ := by
  have he := wordMatrix_bound (fun _ : Fin m ↦ S) (fun _ ↦ r) (fun _ ↦ h)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
  exact he.norm_le (pow_nonneg hr _) x

end ELU
