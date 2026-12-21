/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euclidean weight bounds and relative changes of scale
-/

@[expose] public section
open Finset Real
namespace ELU

variable {d : ℕ} {w : Fin d → ℝ} {c C : ℝ}

/-- Squared length comparison for a vector between two nonnegative constants. -/
theorem sum_sq_between (hc : 0 ≤ c) (h : ∀ j, c ≤ w j ∧ w j ≤ C) :
    (d : ℝ) * c ^ 2 ≤ (∑ j, w j ^ 2) ∧ (∑ j, w j ^ 2) ≤ (d : ℝ) * C ^ 2 := by
  constructor
  · simpa using sum_le_sum (s := univ) (fun j _ ↦ pow_le_pow_left₀ hc (h j).1 2)
  · simpa using sum_le_sum (s := univ)
      (fun j _ ↦ pow_le_pow_left₀ (hc.trans (h j).1) (h j).2 2)

/-- A common interval of strictly positive weights implies a common
bound of order one over the square root of the dimension. -/
theorem normalized_weight_bound (hc : 0 < c) (h : ∀ j, c ≤ w j ∧ w j ≤ C) (j : Fin d) :
    |w j / √(∑ r, w r ^ 2)| ≤ (C / c) / √(d : ℝ) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast j.pos
  have hl : √(d : ℝ) * c ≤ √(∑ r, w r ^ 2) := by
    have ht := Real.sqrt_le_sqrt (sum_sq_between hc.le h).1
    rwa [Real.sqrt_mul hd.le, Real.sqrt_sq hc.le] at ht
  rw [abs_div, abs_of_pos (hc.trans_le (h j).1), abs_of_nonneg (sqrt_nonneg _),
    div_div, mul_comm c]
  exact div_le_div₀ (hc.le.trans ((h j).1.trans (h j).2)) (h j).2 (by positivity) hl

/-- Cauchy–Schwarz for the sum of the weights. -/
theorem abs_sum_le_sqrt_dim (w : Fin d → ℝ) :
    |∑ j, w j| ≤ √(d : ℝ) * √(∑ j, w j ^ 2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ ↦ (1 : ℝ)) w

/-- Relative change in the square root is bounded by relative change in
the squared scale. The identity also holds at zero numerator. -/
theorem abs_sqrt_ratio_sub_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    |√a / √b - 1| ≤ |a - b| / b := by
  have he : |√a / √b - 1| * (√a / √b + 1) = |a - b| / b := by
    rw [← abs_of_pos (by positivity : 0 < √a / √b + 1), ← abs_mul,
      mul_comm (_ - 1), ← sq_sub_sq,
      div_pow, Real.sq_sqrt ha, Real.sq_sqrt hb.le, one_pow, div_sub_one hb.ne',
      abs_div, abs_of_pos hb]
  rw [← he]
  exact le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_left (by positivity))

end ELU
