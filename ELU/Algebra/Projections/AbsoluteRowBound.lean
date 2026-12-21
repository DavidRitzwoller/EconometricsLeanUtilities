/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Covariance.RegressionBound
import Mathlib.Tactic.Linarith

/-!
# From absolute row sums to a Euclidean operator bound
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I : Type*} [Fintype I] {A : Matrix I I ℝ} {R : ℝ}

theorem quadratic_le_of_row_sum (hs : ∀ i j, A i j = A j i)
    (ha : ∀ i, ∑ j, |A i j| ≤ R) (x : I → ℝ) :
    (∑ i, ∑ j, x i * A i j * x j) ≤ R * ∑ i, x i ^ 2 := by
  have ht (i j : I) : 2 * (x i * A i j * x j) ≤ |A i j| * x i ^ 2 + |A j i| * x j ^ 2 := by
    rw [hs j i]
    have h := le_abs_self (x i * A i j * x j)
    rw [abs_mul, abs_mul] at h
    have hu := mul_nonneg (abs_nonneg (A i j)) (sq_nonneg (|x i| - |x j|))
    rw [sub_sq, sq_abs, sq_abs] at hu
    linarith only [h, hu]
  have hr : (∑ i, ∑ j, |A i j| * x i ^ 2) ≤ R * ∑ i, x i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)
  have h := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦ ht i j
  simp only [← mul_sum, sum_add_distrib] at h
  rw [sum_comm (f := fun i j ↦ |A j i| * x j ^ 2)] at h
  linarith only [hr, h]

theorem euclideanBound_of_psd_row_sum (hp : A.PosSemidef) (hr : 0 ≤ R)
    (ha : ∀ i, ∑ j, |A i j| ≤ R) : EuclideanBound A R := by
  refine euclideanBound_of_psd_upper hp hr (quadratic_le_of_row_sum ?_ ha)
  intro i j
  simpa using hp.1.apply j i

end ELU
