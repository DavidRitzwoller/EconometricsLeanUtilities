/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.TensorProducts.MatrixContraction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Addition and finite sums of Euclidean operator bounds
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I J K : Type*} [Fintype I] [Fintype J]
  {A B : Matrix I J ℝ} {r s : ℝ}

theorem euclideanBound_of_norm (h : ∀ x, ‖coordinateOperator A x‖ ≤ r * ‖x‖) :
    EuclideanBound A r := by
  intro x
  have ht := pow_le_pow_left₀ (norm_nonneg _) (h (WithLp.toLp 2 x)) 2
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, coordinateOperator_apply] at ht
  simpa only [Real.norm_eq_abs, sq_abs] using ht

theorem coordinateOperator_add (A B : Matrix I J ℝ) (x : EuclideanSpace ℝ J) :
    coordinateOperator (A + B) x = coordinateOperator A x + coordinateOperator B x := by
  ext i
  rw [coordinateOperator_apply, add_mulVec]
  rfl

theorem coordinateOperator_sub (A B : Matrix I J ℝ) (x : EuclideanSpace ℝ J) :
    coordinateOperator (A - B) x = coordinateOperator A x - coordinateOperator B x := by
  ext i
  rw [coordinateOperator_apply, sub_mulVec]
  rfl

theorem coordinateOperator_sum (t : Finset K) (U : K → Matrix I J ℝ)
    (x : EuclideanSpace ℝ J) :
    coordinateOperator (∑ k ∈ t, U k) x = ∑ k ∈ t, coordinateOperator (U k) x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    ext i
    rw [coordinateOperator_apply, zero_mulVec]
    rfl
  | @insert k t hk ih => rw [sum_insert hk, sum_insert hk, coordinateOperator_add, ih]

theorem EuclideanBound.add (ha : EuclideanBound A r) (hb : EuclideanBound B s)
    (hr : 0 ≤ r) (hs : 0 ≤ s) : EuclideanBound (A + B) (r + s) := by
  apply euclideanBound_of_norm
  intro x
  rw [coordinateOperator_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha.norm_le hr x) (hb.norm_le hs x))

theorem EuclideanBound.sub (ha : EuclideanBound A r) (hb : EuclideanBound B s)
    (hr : 0 ≤ r) (hs : 0 ≤ s) : EuclideanBound (A - B) (r + s) := by
  apply euclideanBound_of_norm
  intro x
  rw [coordinateOperator_sub, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ha.norm_le hr x) (hb.norm_le hs x))

theorem EuclideanBound.sum (t : Finset K) {U : K → Matrix I J ℝ} {v : K → ℝ}
    (hu : ∀ k, EuclideanBound (U k) (v k)) (hv : ∀ k, 0 ≤ v k) :
    EuclideanBound (∑ k ∈ t, U k) (∑ k ∈ t, v k) := by
  apply euclideanBound_of_norm
  intro x
  rw [coordinateOperator_sum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ (hu k).norm_le (hv k) x)

theorem EuclideanBound.smul (ha : EuclideanBound A r) (t : ℝ) :
    EuclideanBound (t • A) (|t| * r) := by
  intro x
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, sq_abs, ← Finset.mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha _) (sq_nonneg _)

end ELU
