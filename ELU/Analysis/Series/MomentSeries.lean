/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Geometric bounds for factorially weighted moments

Use one term of the exponential series to bound the quotient of a
power by a factorial. The second estimate allows a shift of two orders.
-/

@[expose] public section
open Real
namespace ELU

variable {K t B : ℝ}

theorem shifted_index_sq (n : ℕ) : ((n : ℝ) + 2) ^ 2 ≤ 4 * (4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ (4 : ℝ) n, Nat.cast_succ]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem moment_series_term (hB : 0 ≤ B) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hs : 4 * exp 1 * K * t ≤ 1 / 2) (n : ℕ) :
    t ^ n / n.factorial * (B * (K * n) ^ n) ≤ B * (1 / 2) ^ n := by
  have he := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg _) n
  have hh : exp (n : ℝ) = exp 1 ^ n := by simpa only [mul_one] using Real.exp_natCast_mul n 1
  rw [hh] at he
  have h : exp 1 * K * t ≤ 1 / 2 := by
    linarith [show 0 ≤ exp 1 * K * t by positivity]
  calc
    _ = B * (K * t) ^ n * ((n : ℝ) ^ n / n.factorial) := by rw [mul_pow, mul_pow]; ring
    _ ≤ B * (K * t) ^ n * (exp 1 ^ n) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = B * (exp 1 * K * t) ^ n := by simp only [mul_pow]; ring
    _ ≤ _ := by gcongr

theorem moment_series_term_two (hB : 0 ≤ B) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hs : 4 * exp 1 * K * t ≤ 1 / 2) (n : ℕ) :
    t ^ n / n.factorial * (B * (K * ((n : ℝ) + 2)) ^ (n + 2)) ≤
      4 * exp 2 * B * K ^ 2 * (1 / 2) ^ n := by
  have he := Real.pow_div_factorial_le_exp ((n : ℝ) + 2) (by positivity) n
  have hh : exp (n : ℝ) = exp 1 ^ n := by simpa only [mul_one] using Real.exp_natCast_mul n 1
  rw [exp_add, hh] at he
  calc
    _ = B * K ^ 2 * (K * t) ^ n * (((n : ℝ) + 2) ^ 2 *
          (((n : ℝ) + 2) ^ n / n.factorial)) := by
      rw [pow_add]
      simp only [mul_pow]
      ring
    _ ≤ B * K ^ 2 * (K * t) ^ n * ((4 * 4 ^ n) * (exp 1 ^ n * exp 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (shifted_index_sq n) he (by positivity) (by positivity)) (by positivity)
    _ = 4 * exp 2 * B * K ^ 2 * (4 * exp 1 * K * t) ^ n := by simp only [mul_pow]; ring
    _ ≤ _ := by gcongr

end ELU
