/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Moments.ResidualDirection
public import ELU.Algebra.Matrices.CovarianceEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Local bounds for the removed part of a regression
-/

@[expose] public section
open Matrix Finset Real
namespace ELU

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {D : ℝ}

/-- Rowwise bound including the coordinate in the direction of the
regressor and the same coordinate after applying the covariance. -/
noncomputable def residualLoad (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  1 / (n : ℝ) + (unitDirection x i) ^ 2 + ((A *ᵥ unitDirection x) i) ^ 2

theorem residualLoad_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    0 ≤ residualLoad A x i := by unfold residualLoad; positivity

/-- The intercept and the fitted component together. -/
noncomputable def removedRows (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.of (residualWeight x)

theorem removedRows_apply (x : Fin n → ℝ) (i j : Fin n) :
    removedRows x i j = 1 / (n : ℝ) + unitDirection x i * unitDirection x j := by
  have h := unitDirection_products 1 x i j
  rw [one_mulVec, one_mulVec] at h
  rw [removedRows, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, residualWeight,
    centerWeight, h]
  ring

theorem removedRows_sq (x : Fin n → ℝ) (i : Fin n) :
    ∑ j, removedRows x i j ^ 2 ≤ 2 * (1 / (n : ℝ) + (unitDirection x i) ^ 2) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
  have hx : ∑ j, (unitDirection x j) ^ 2 ≤ 1 := by
    by_cases h : x = 0
    · simp [h, unitDirection]
    simpa only [dotProduct, sq] using (unitDirection_sq h).le
  calc
    _ ≤ ∑ j : Fin n, (2 * (1 / (n : ℝ)) ^ 2 +
        2 * (unitDirection x i) ^ 2 * (unitDirection x j) ^ 2) := by
      refine sum_le_sum fun j _ ↦ ?_
      rw [removedRows_apply]
      nlinarith [sq_nonneg (1 / (n : ℝ) - unitDirection x i * unitDirection x j)]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
        show (n : ℝ) * (2 * (1 / (n : ℝ)) ^ 2) = 2 * (1 / (n : ℝ)) by field_simp]
      linarith [mul_le_mul_of_nonneg_left hx (sq_nonneg (unitDirection x i))]

theorem removedRows_mixed (ha : A.IsHermitian)
    (hs : ∀ i, |∑ j, A i j| ≤ D) (hD : 1 ≤ D)
    (x : Fin n → ℝ) (i k : Fin n) :
    |(removedRows x * A) i k| ≤ D * (residualLoad A x i + residualLoad A x k) := by
  have he (j : Fin n) : A j k = A k j := ha.apply k j
  have ht : (removedRows x * A) i k =
      1 / (n : ℝ) * (∑ j, A k j) + unitDirection x i * (A *ᵥ unitDirection x) k := by
    simp only [Matrix.mul_apply, removedRows_apply, he, add_mul, sum_add_distrib,
      ← Finset.mul_sum, mul_assoc, Matrix.mulVec, dotProduct]
    simp_rw [mul_comm (unitDirection x _) (A k _)]
  rw [ht]
  refine (abs_add_le _ _).trans (le_trans (b := 1 / (n : ℝ) * D +
    ((unitDirection x i) ^ 2 + ((A *ᵥ unitDirection x) k) ^ 2)) (add_le_add ?_ ?_) ?_)
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
    exact mul_le_mul_of_nonneg_left (hs k) (by positivity)
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (unitDirection x i - (A *ᵥ unitDirection x) k),
      sq_nonneg (unitDirection x i + (A *ᵥ unitDirection x) k)]
  · unfold residualLoad
    nlinarith [show 0 ≤ D * (1 / (n : ℝ)) by positivity, sq_nonneg (unitDirection x k),
      sq_nonneg ((A *ᵥ unitDirection x) i),
      mul_le_mul_of_nonneg_right hD (sq_nonneg (unitDirection x i)),
      mul_le_mul_of_nonneg_right hD (sq_nonneg (unitDirection x k)),
      mul_le_mul_of_nonneg_right hD (sq_nonneg ((A *ᵥ unitDirection x) k)),
      mul_le_mul_of_nonneg_right hD (sq_nonneg ((A *ᵥ unitDirection x) i))]

end ELU
