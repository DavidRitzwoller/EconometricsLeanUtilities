/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Differentiation.SegmentChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relative Taylor bounds using only endpoint values

Control the segment by its initial value for a small relative speed.
For larger speeds, bound the difference directly by the endpoints.
This form can be integrated over a family of conditional probabilities.
-/

@[expose] public section
open Real Set
namespace ELU

variable {F G H : ℝ → ℝ} {a : ℝ}

theorem endpoint_taylor (ha : 0 ≤ a)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (G t) t)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G (H t) t)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < F t)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, |G t| ≤ a * F t)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, |H t| ≤ 3 * a ^ 2 * F t) :
    |F 1 - F 0| ≤ exp 1 * a * (F 0 + F 1) ∧
      |F 1 - F 0 - G 0| ≤ 3 * exp 1 * a ^ 2 * (F 0 + F 1) := by
  have hi := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have hj := right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have hx := hp 0 hi
  have hy := hp 1 hj
  rcases le_total a 1 with hl|hl
  · have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : F t ≤ (F 0 + F 1) * exp 1 := by
      refine (segment_relative_change hd hp h1 ht).1.trans ?_
      exact mul_le_mul (le_add_of_nonneg_right hy.le) (exp_le_exp.mpr hl)
        (exp_pos _).le (by positivity)
    constructor
    · refine segment_change hd (fun t ht ↦ (h1 t ht).trans ?_) hj
      exact (mul_le_mul_of_nonneg_left (hb t ht) ha).trans_eq (by ring)
    · refine segment_remainder hd he (fun t ht ↦ (h2 t ht).trans ?_)
      exact (mul_le_mul_of_nonneg_left (hb t ht) (by positivity)).trans_eq (by ring)
  have hdiff : |F 1 - F 0| ≤ F 0 + F 1 := by
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_of_pos hx, abs_of_pos hy, add_comm]
  have hle := Real.one_le_exp_iff.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have hu := one_le_mul_of_one_le_of_one_le hle hl
  have hw := mul_le_mul_of_nonneg_right hu ha
  have hk : 1 + a ≤ 3 * exp 1 * a ^ 2 := by linarith only [hl,hw]
  constructor
  · exact hdiff.trans (le_mul_of_one_le_left (by positivity) hu)
  · refine (abs_sub _ _).trans ((add_le_add hdiff (h1 0 hi)).trans ?_)
    have hh := mul_le_mul_of_nonneg_right hk (add_pos hx hy).le
    linarith only [hh, mul_nonneg ha hy.le]

end ELU
