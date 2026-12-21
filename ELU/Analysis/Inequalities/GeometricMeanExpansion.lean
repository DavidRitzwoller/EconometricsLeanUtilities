/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear term in the perturbation of a geometric mean

Use the exact quadratic remainder in the arithmetic–geometric mean
identity. Only the initial entries need a lower bound away from zero.
-/

@[expose] public section
open Real
namespace ELU

variable {x y u v D R : ℝ}

/-- Rationalize the difference, with the second argument bounded below. -/
theorem abs_sqrt_sub_sqrt_mul_le (hx : 0 ≤ x) (hu : 0 ≤ u) :
    |√x - √u| * √u ≤ |x - u| := by
  calc
    _ ≤ |√x - √u| * (√x + √u) := by
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sqrt_nonneg _)) (abs_nonneg _)
    _ = |x - u| := by
      rw [← abs_of_nonneg (show 0 ≤ √x + √u by positivity), ← abs_mul]
      congr 1
      nlinarith only [sq_sqrt hx, sq_sqrt hu]

theorem abs_sqrt_sub_one_le (hx : 0 ≤ x) : |√x - 1| ≤ |x - 1| := by
  simpa using abs_sqrt_sub_sqrt_mul_le hx zero_le_one

/-- The exact Taylor remainder in the square root coordinates. -/
theorem geometric_mean_linear_identity (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x * y) - √(u * v) - ((x - u) + (y - v)) / 2 =
      -((√x - √u) - (√y - √v)) * ((√x - √y) + (√u - √v)) / 2 := by
  rw [Real.sqrt_mul hx, Real.sqrt_mul hu]
  nlinarith only [sq_sqrt hu, sq_sqrt hv, sq_sqrt hx, sq_sqrt hy]

/-- A uniform second-order estimate permitting either new entry to
vanish. D controls the initial distance from one, R the change. -/
theorem geometric_mean_remainder (hd : D ≤ 1 / 2)
    (hu : |u - 1| ≤ D) (hv : |v - 1| ≤ D)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxu : |x - u| ≤ R) (hyv : |y - v| ≤ R) :
    |√(x * y) - √(u * v) - ((x - u) + (y - v)) / 2| ≤ 8 * D * R + 8 * R ^ 2 := by
  have ha : 1 / 2 ≤ u := by linarith [(abs_le.mp hu).1]
  have hb : 1 / 2 ≤ v := by linarith [(abs_le.mp hv).1]
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have h1 : |√x - √u| ≤ 2 * R := by
    have hl : 1 / 2 ≤ √u := Real.le_sqrt_of_sq_le (by linarith)
    linarith only [(abs_sqrt_sub_sqrt_mul_le hx hu0).trans hxu,
      mul_le_mul_of_nonneg_left hl (abs_nonneg (√x - √u))]
  have h2 : |√y - √v| ≤ 2 * R := by
    have hl : 1 / 2 ≤ √v := Real.le_sqrt_of_sq_le (by linarith)
    linarith only [(abs_sqrt_sub_sqrt_mul_le hy hv0).trans hyv,
      mul_le_mul_of_nonneg_left hl (abs_nonneg (√y - √v))]
  have h3 : |√u - √v| ≤ 2 * D := by
    rw [← sub_sub_sub_cancel_right (√u) (√v) 1]
    exact (abs_sub _ _).trans (by linarith [(abs_sqrt_sub_one_le hu0).trans hu,
      (abs_sqrt_sub_one_le hv0).trans hv])
  have h4 : |(√x - √u) - (√y - √v)| ≤ 4 * R :=
    (abs_sub _ _).trans (by linarith)
  have h5 : |(√x - √y) + (√u - √v)| ≤ 4 * R + 4 * D := by
    rw [show (√x - √y) + (√u - √v) =
      ((√x - √u) - (√y - √v)) + 2 * (√u - √v) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                                     linarith)
  rw [geometric_mean_linear_identity hu0 hv0 hx hy, abs_div, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hp := (abs_nonneg _).trans h4
  linarith only [mul_le_mul h4 h5 (abs_nonneg _) hp]

end ELU
