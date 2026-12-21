/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Series.MomentSeries
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A factorial series with a fixed nonnegative integer shift
-/

@[expose] public section
open Real
namespace ELU

variable {B K t : ℝ}

theorem shifted_index_power (n q : ℕ) :
    ((n : ℝ) + q) ^ q ≤ ((q : ℝ) + 1) ^ q * ((2 : ℝ) ^ q) ^ n := by
  have h : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
  have h' : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  rw [← pow_mul, Nat.mul_comm q n, pow_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  linarith only [h, mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) q)]

theorem moment_series_term_shift (hB : 0 ≤ B) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (q : ℕ) (hs : 2 ^ q * exp 1 * K * t ≤ 1 / 2) (n : ℕ) :
    t ^ n / n.factorial * (B * (K * ((n : ℝ) + q)) ^ (n + q)) ≤
      ((q : ℝ) + 1) ^ q * exp q * B * K ^ q * (1 / 2) ^ n := by
  have he := Real.pow_div_factorial_le_exp ((n : ℝ) + q) (by positivity) n
  have hh : exp (n : ℝ) = exp 1 ^ n := by simpa only [mul_one] using Real.exp_natCast_mul n 1
  rw [exp_add, hh] at he
  calc
    _ = B * K ^ q * (K * t) ^ n * (((n : ℝ) + q) ^ q *
          (((n : ℝ) + q) ^ n / n.factorial)) := by
      rw [pow_add]
      simp only [mul_pow]
      ring
    _ ≤ B * K ^ q * (K * t) ^ n * ((((q : ℝ) + 1) ^ q * (2 ^ q) ^ n) *
          (exp 1 ^ n * exp q)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (shifted_index_power n q) he (by positivity) (by positivity)) (by positivity)
    _ = ((q : ℝ) + 1) ^ q * exp q * B * K ^ q * (2 ^ q * exp 1 * K * t) ^ n := by
      simp only [mul_pow]
      ring
    _ ≤ _ := by gcongr

end ELU
