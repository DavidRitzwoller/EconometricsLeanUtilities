/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Series.MomentSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Fourth-order shift in a factorially weighted series
-/

@[expose] public section
open Real
namespace ELU

variable {K t B : ℝ}

theorem shifted_index_fourth (n : ℕ) :
    ((n : ℝ) + 4) ^ 4 ≤ 256 * (16 : ℝ) ^ n := by
  have ht : ((n : ℝ) + 4) ^ 2 ≤ 16 * (4 : ℝ) ^ n := by
    nlinarith [shifted_index_sq n, Nat.cast_nonneg (α := ℝ) n]
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) ht 2).trans_eq ?_
  rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
  norm_num

theorem moment_series_term_four (hB : 0 ≤ B) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hs : 16 * exp 1 * K * t ≤ 1 / 2) (n : ℕ) :
    t ^ n / n.factorial * (B * (K * ((n : ℝ) + 4)) ^ (n + 4)) ≤
      256 * exp 4 * B * K ^ 4 * (1 / 2) ^ n := by
  have he := Real.pow_div_factorial_le_exp ((n : ℝ) + 4) (by positivity) n
  have hh : exp (n : ℝ) = exp 1 ^ n := by simpa only [mul_one] using Real.exp_natCast_mul n 1
  rw [exp_add, hh] at he
  calc
    _ = B * K ^ 4 * (K * t) ^ n * (((n : ℝ) + 4) ^ 4 *
          (((n : ℝ) + 4) ^ n / n.factorial)) := by
      rw [pow_add]
      simp only [mul_pow]
      ring
    _ ≤ B * K ^ 4 * (K * t) ^ n * ((256 * 16 ^ n) * (exp 1 ^ n * exp 4)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (shifted_index_fourth n) he (by positivity) (by positivity)) (by positivity)
    _ = 256 * exp 4 * B * K ^ 4 * (16 * exp 1 * K * t) ^ n := by simp only [mul_pow]; ring
    _ ≤ _ := by gcongr

end ELU
