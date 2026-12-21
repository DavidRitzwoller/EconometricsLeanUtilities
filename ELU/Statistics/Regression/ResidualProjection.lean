/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Residualization
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Rows of the projection off a constant and one regressor

The regressor supplied to the projection matrix has already been centered.
The response may have any mean. The coefficients are written entry by entry
so that they can be applied to a random array with a fixed regressor.
-/

@[expose] public section
open Finset
namespace ELU

variable {n : ℕ}

/-- A row of the orthogonal projection off the constant vector. -/
noncomputable def centerWeight (i k : Fin n) : ℝ :=
  (if i = k then 1 else 0) - 1 / (n : ℝ)

/-- A row of the residual projection for a centered regressor. -/
noncomputable def residualWeight (x : Fin n → ℝ) (i k : Fin n) : ℝ :=
  centerWeight i k - x i * x k / (∑ l, x l ^ 2)

/-- The centering row acts by subtracting the sample mean. -/
theorem sum_centerWeight_mul (y : Fin n → ℝ) (i : Fin n) :
    ∑ k, centerWeight i k * y k = center y i := by
  simp only [centerWeight, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, ← mul_sum, center, sampleMean]
  ring

/-- The residual projection subtracts the mean and the fitted component. -/
theorem sum_residualWeight_mul (x y : Fin n → ℝ) (i : Fin n) :
    ∑ k, residualWeight x i k * y k =
      center y i - ((∑ k, y k * x k) / (∑ l, x l ^ 2)) * x i := by
  simp only [residualWeight, sub_mul, sum_sub_distrib, sum_centerWeight_mul]
  congr 1
  rw [div_eq_mul_inv (∑ k, y k * x k), sum_mul, sum_mul]
  exact sum_congr rfl fun k _ ↦ by ring

/-- Every projection row sums to zero for a centered regressor. -/
theorem sum_residualWeight (x : Fin n → ℝ) (hx : ∑ k, x k = 0) (i : Fin n) :
    ∑ k, residualWeight x i k = 0 := by
  simpa only [mul_one, one_mul, center, sampleMean_const (Fin.pos i), hx, zero_div,
    zero_mul, sub_zero, sub_self] using sum_residualWeight_mul x (fun _ ↦ 1) i

/-- The residual projection annihilates the regressor. -/
theorem sum_residualWeight_regressor (x : Fin n → ℝ) (hx : ∑ k, x k = 0)
    (hv : 0 < ∑ k, x k ^ 2) (i : Fin n) :
    ∑ k, residualWeight x i k * x k = 0 := by
  rw [sum_residualWeight_mul]
  simp only [center, sampleMean, hx, zero_div, sub_zero, ← sq, div_self hv.ne',
    one_mul, sub_self]

/-- The projection of the centered response agrees with residualization. -/
theorem sum_residualWeight_center (y w : Fin n → ℝ) (i : Fin n) :
    ∑ k, residualWeight (center w) i k * center y k = residualize y w i := by
  rw [sum_residualWeight_mul, center_idempotent]
  rfl

/-- First subtracting any multiple of the centered regressor leaves the
projected response unchanged. -/
theorem residualize_eq_project_sub (y w : Fin n → ℝ) (b : ℝ)
    (hv : 0 < ∑ k, center w k ^ 2) (i : Fin n) :
    residualize y w i =
      ∑ k, residualWeight (center w) i k * (center y k - b * center w k) := by
  simp only [mul_sub, sum_sub_distrib, sum_residualWeight_center,
    mul_left_comm _ b, ← mul_sum, sum_residualWeight_regressor _ (sum_center w) hv,
    mul_zero, sub_zero]

/-- If a projection row vanishes, the regressor is constant away from that
row's index. Two distinct values elsewhere therefore suffice for positivity. -/
theorem residualWeight_ne_zero (x : Fin n → ℝ) (i k l : Fin n)
    (hk : i ≠ k) (hl : i ≠ l) (hkl : x k ≠ x l) : residualWeight x i ≠ 0 := by
  intro h
  have he (j : Fin n) (hj : i ≠ j) :
      x i * x j / (∑ r, x r ^ 2) = -(1 / n : ℝ) := by
    have := congrFun h j
    simp only [residualWeight, centerWeight, ite_eq_right hj, Pi.zero_apply, zero_sub] at this
    exact (sub_eq_zero.mp this).symm
  have hne : -(1 / n : ℝ) ≠ 0 :=
    neg_ne_zero.mpr (one_div_ne_zero (by exact_mod_cast (Fin.pos i).ne'))
  have hxi : x i ≠ 0 := fun h0 ↦ hne (by rw [← he k hk, h0, zero_mul, zero_div])
  have hd : (∑ r, x r ^ 2) ≠ 0 := fun h0 ↦ hne (by rw [← he k hk, h0, div_zero])
  exact hkl (mul_left_cancel₀ hxi ((div_left_inj₀ hd).mp ((he k hk).trans (he l hl).symm)))

/-- A nonzero real vector has positive sum of squares. -/
theorem sum_sq_pos_of_ne_zero {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    0 < ∑ k, x k ^ 2 := by
  refine lt_of_le_of_ne (sum_nonneg fun i _ ↦ sq_nonneg _) fun he ↦ hx ?_
  exact funext fun k ↦ (sum_sq_eq_zero_iff univ x).mp he.symm k (mem_univ k)

/-- The ordinary least squares slope of the centered response on the centered
regressor. It is defined to be zero for a constant regressor. -/
noncomputable def centeredSlope (y w : Fin n → ℝ) : ℝ :=
  (∑ i, center y i * center w i) / (∑ i, center w i ^ 2)

/-- Exact loss difference from fitting the centered slope. -/
theorem centered_loss_eq (y w : Fin n → ℝ) (b : ℝ) :
    ∑ k, (center y k - b * center w k) ^ 2 =
      ∑ k, residualize y w k ^ 2 + (b - centeredSlope y w) ^ 2 * ∑ k, center w k ^ 2 := by
  have ho : ∑ i, residualize y w i * center w i = 0 := by
    by_cases hw : center w = 0
    · simp [hw]
    · exact sum_residualize_mul_center y w (sum_sq_pos_of_ne_zero hw)
  calc
    _ = ∑ k, (residualize y w k ^ 2 + (b - centeredSlope y w) ^ 2 * center w k ^ 2 -
        2 * (b - centeredSlope y w) * (residualize y w k * center w k)) := by
      refine sum_congr rfl fun i _ ↦ ?_
      unfold residualize centeredSlope
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ho, mul_zero, sub_zero]

/-- The centered least squares problem has the stated unique solution whenever
the regressor is nonconstant. -/
theorem centered_loss_min_iff (y w : Fin n → ℝ) (hw : 0 < ∑ i, center w i ^ 2)
    (b : ℝ) :
    (∀ a : ℝ, (∑ k, (center y k - b * center w k) ^ 2) ≤
      ∑ k, (center y k - a * center w k) ^ 2) ↔ b = centeredSlope y w := by
  simp only [centered_loss_eq, add_le_add_iff_left]
  constructor
  · intro h
    have he := h (centeredSlope y w)
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul] at he
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_left he hw) (sq_nonneg _)))
  · rintro rfl a
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact mul_nonneg (sq_nonneg _) hw.le

end ELU
