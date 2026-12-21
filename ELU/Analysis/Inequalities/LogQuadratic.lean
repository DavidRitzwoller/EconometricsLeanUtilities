/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniform expansion of the logarithm of a quadratic polynomial

Use the Taylor remainder for the logarithm, then bound the cubic and
quartic cross terms uniformly in both coefficients.
-/

@[expose] public section
open Real
namespace ELU

/-- Uniform cubic Taylor remainder of the logarithm on a compact interval. -/
theorem abs_log_quadratic_remainder {x : ℝ} (hx : |x| ≤ 3 / 4) :
    |x + x ^ 2 / 2 + log (1 - x)| ≤ 4 * |x| ^ 3 := by
  have he := abs_log_sub_add_sum_range_le (show |x| < 1 by linarith) 2
  norm_num [Finset.sum_range_succ] at he
  refine he.trans ((div_le_iff₀ (by linarith : 0 < 1 - |x|)).mpr ?_)
  nlinarith [mul_le_mul_of_nonneg_right hx (pow_nonneg (abs_nonneg x) 3)]

/-- A quadratic polynomial stays in the Taylor interval for small arguments. -/
theorem abs_linear_add_quadratic {a b u : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hu : |u| ≤ 1 / 4) : |2 * a * u + b * u ^ 2| ≤ 3 * |u| := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * 1 * |u| + 1 * |u| ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [abs_nonneg u]

/-- Uniform expansion including both polynomial cross terms. -/
theorem abs_log_linear_quadratic {a b u : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hu : |u| ≤ 1 / 4) :
    |-a * u - log (1 - 2 * a * u - b * u ^ 2) / 2 -
      (b + 2 * a ^ 2) * u ^ 2 / 2| ≤ 56 * |u| ^ 3 := by
  let x := 2 * a * u + b * u ^ 2
  have hx : |x| ≤ 3 * |u| := abs_linear_add_quadratic ha hb hu
  have hl := abs_log_quadratic_remainder (show |x| ≤ 3 / 4 by linarith)
  have ht : |x + x ^ 2 / 2 + log (1 - x)| ≤ 4 * (3 * |u|) ^ 3 := by
    apply hl.trans
    gcongr
  have he : -a * u - log (1 - 2 * a * u - b * u ^ 2) / 2 -
      (b + 2 * a ^ 2) * u ^ 2 / 2 =
      -(x + x ^ 2 / 2 + log (1 - x)) / 2 + a * b * u ^ 3 + b ^ 2 * u ^ 4 / 4 := by
    rw [sub_sub 1 (2 * a * u) (b * u ^ 2)]
    unfold x
    ring
  rw [he]
  have h₁ : |a * b * u ^ 3| ≤ 1 * 1 * |u| ^ 3 := by
    rw [abs_mul, abs_mul, abs_pow]
    gcongr
  have h₂ : |b ^ 2 * u ^ 4| ≤ 1 ^ 2 * |u| ^ 4 := by
    rw [abs_mul, abs_pow, abs_pow]
    gcongr
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith [mul_le_mul_of_nonneg_right hu (pow_nonneg (abs_nonneg u) 3),
    pow_nonneg (abs_nonneg u) 3]

end ELU
