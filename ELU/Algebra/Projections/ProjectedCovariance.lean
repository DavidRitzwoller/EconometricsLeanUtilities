/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Projections.CenteredCovariance
import Mathlib.Tactic.Ring

/-!
# Change in centered covariance after one regression

A covariance with zero row sums is unchanged by centering. Projection
off a regressor therefore gives just two linear corrections and a
quadratic correction.
-/

@[expose] public section
open Finset Matrix
open scoped Matrix
namespace ELU

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- If a symmetric matrix has zero row sums, its image is centered. -/
theorem sum_mulVec_zero (ha : A.IsHermitian) (hz : ∀ i, ∑ j, A i j = 0)
    (x : Fin n → ℝ) : (∑ i, (A *ᵥ x) i) = 0 := by
  have he (i j : Fin n) : A i j = A j i := ha.apply _ _
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_comm]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.sum_mul, show (∑ i, A i j) = 0 from
    (sum_congr rfl (fun i _ ↦ he i j)).trans (hz j), zero_mul]

/-- Projection of a centered vector. There is no contribution from the
intercept. -/
theorem project_centered_apply (x y : Fin n → ℝ) (hy : ∑ i, y i = 0) (i : Fin n) :
    (∑ k, residualWeight x i k * y k) = y i - (y ⬝ᵥ x) / (∑ l, x l ^ 2) * x i := by
  rw [sum_residualWeight_mul]
  simp only [center, sampleMean, hy, zero_div, sub_zero, dotProduct]

/-- Left projection of a symmetric centered matrix. -/
theorem project_centered_left (ha : A.IsHermitian) (hz : ∀ i, ∑ j, A i j = 0)
    (x : Fin n → ℝ) (i k : Fin n) :
    (Matrix.of (residualWeight x) * A) i k =
      A i k - (A *ᵥ x) k / (∑ l, x l ^ 2) * x i := by
  have he (j : Fin n) : A j k = A k j := ha.apply _ _
  simp only [Matrix.mul_apply, Matrix.of_apply, he]
  exact project_centered_apply x (A k) (hz k) i

/-- Exact entrywise change for the residual covariance. -/
theorem residual_congruence_sub (ha : A.IsHermitian) (hz : ∀ i, ∑ j, A i j = 0)
    (x : Fin n → ℝ) (i k : Fin n) :
    let P := Matrix.of (residualWeight x)
    (P * A * Pᵀ) i k - A i k =
      -(x i * (A *ᵥ x) k + (A *ᵥ x) i * x k) / (∑ l, x l ^ 2) +
        (x ⬝ᵥ (A *ᵥ x)) / (∑ l, x l ^ 2) ^ 2 * x i * x k := by
  intro P
  let N := ∑ l, x l ^ 2
  have he (j : Fin n) : (P * A) i j * Pᵀ j k =
      residualWeight x k j * A i j -
        residualWeight x k j * (A *ᵥ x) j * (x i / N) := by
    rw [project_centered_left ha hz, Matrix.transpose_apply]
    simp only [P, N, Matrix.of_apply]
    ring
  rw [Matrix.mul_apply, sum_congr rfl (fun j _ ↦ he j), sum_sub_distrib,
    ← Finset.sum_mul, project_centered_apply x (A i) (hz i),
    project_centered_apply x _ (sum_mulVec_zero ha hz x), dotProduct_comm (_ *ᵥ _) x]
  change (A i k - (A *ᵥ x) i / N * x k -
    ((A *ᵥ x) k - (x ⬝ᵥ (A *ᵥ x)) / N * x k) * (x i / N)) - A i k = _
  unfold N
  ring

end ELU
