/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common exponential bound for a quadratic approximation

Compare a complex number in the closed unit disk with a positive
Gaussian factor. The quadratic Taylor error is allowed to grow cubically
or faster. The bound on each factor stays uniformly away from zero.
-/

@[expose] public section
open Real
namespace ELU

/-- A cubic bound, also valid where the quadratic approximation is negative. -/
theorem gaussian_exp_cubic {u : ℝ} (hu : 0 ≤ u) :
    |exp (-(u ^ 2 / 2)) - (1 - u ^ 2 / 2)| ≤ u ^ 3 := by
  have h0 := Real.add_one_le_exp (-(u ^ 2 / 2))
  rw [abs_of_nonneg (by linarith : 0 ≤ exp (-(u ^ 2 / 2)) - (1 - u ^ 2 / 2))]
  rcases le_total u 1 with h | h
  · have hx : ‖-(u ^ 2 / 2)‖ ≤ 1 := by
      rw [norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ u ^ 2 / 2)]
      nlinarith
    have he := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le
      (x := -(u ^ 2 / 2)) (by simpa only [Real.norm_eq_abs] using hx))
    nlinarith [mul_nonneg (pow_nonneg hu 3) (sub_nonneg.mpr h), pow_nonneg hu 3]
  · have ht : exp (-(u ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr h)]

/-- An exponential envelope for both factors and a relative error
comparison suitable for a product estimate. -/
theorem quadratic_gaussian_envelope {z : ℂ} {u p : ℝ} (hu : 0 ≤ u) (hp : u ^ 3 ≤ p)
    (hz : ‖z‖ ≤ 1) (he : ‖z - ((1 - u ^ 2 / 2 : ℝ) : ℂ)‖ ≤ p / 2) :
    ‖z‖ ≤ exp (-(u ^ 2 / 2) + p) ∧
    ‖(exp (-(u ^ 2 / 2)) : ℂ)‖ ≤ exp (-(u ^ 2 / 2) + p) ∧
    ‖z - (exp (-(u ^ 2 / 2)) : ℂ)‖ ≤ exp (-(u ^ 2 / 2) + p) * (4 * p) := by
  have hp' := (pow_nonneg hu 3).trans hp
  have ht := Real.add_one_le_exp (-(u ^ 2 / 2) + p)
  have hl : 1 / 2 ≤ exp (-(u ^ 2 / 2) + p) ∧ ‖z‖ ≤ exp (-(u ^ 2 / 2) + p) := by
    rcases le_total u 1 with h | h
    · have hs : 0 ≤ 1 - u ^ 2 / 2 := by nlinarith
      have hh := (norm_sub_norm_le z ((1 - u ^ 2 / 2 : ℝ) : ℂ)).trans he
      rw [Complex.norm_real, Real.norm_of_nonneg hs] at hh
      constructor <;> nlinarith
    · have h' := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr h)
      constructor <;> nlinarith
  refine ⟨hl.2, ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (le_add_of_nonneg_right hp')
  · have hh := dist_triangle z ((1 - u ^ 2 / 2 : ℝ) : ℂ) (exp (-(u ^ 2 / 2)) : ℂ)
    simp only [dist_eq_norm] at hh
    rw [norm_sub_rev ((1 - u ^ 2 / 2 : ℝ) : ℂ) _, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at hh
    linarith only [he, hh, (gaussian_exp_cubic hu).trans hp, hp',
      mul_le_mul_of_nonneg_right hl.1 hp']

end ELU
