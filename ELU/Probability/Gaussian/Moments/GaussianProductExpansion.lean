/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Moments.GaussianProductMGF
import ELU.Analysis.Inequalities.LogQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A uniform log moment expansion for Gaussian products

The same bound holds for singular and nonsingular bivariate laws.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace ELU

/-- Throughout the interval of radius one quarter, the exponential moment
is finite and its logarithm has a uniform cubic remainder. -/
theorem standardizedProduct_expansion {ρ t : ℝ} (hρ : |ρ| ≤ 1) (ht : |t| ≤ 1 / 4) :
    Integrable (fun z ↦ exp (t * standardizedProduct ρ z)) standardPair ∧
      |cgf (standardizedProduct ρ) standardPair t - t ^ 2 / 2| ≤ 56 * |t| ^ 3 := by
  have hr : ρ ^ 2 ≤ 1 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hb : |1 - ρ ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hr)]
    linarith [sq_nonneg ρ]
  let u := t / √(1 + ρ ^ 2)
  have hs : 1 ≤ √(1 + ρ ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [sq_nonneg ρ]
  have hu : |u| ≤ |t| := by
    unfold u
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_self (abs_nonneg _) hs
  have hx := abs_linear_add_quadratic hρ hb (hu.trans ht)
  have hd : 0 < 1 - 2 * ρ * u - (1 - ρ ^ 2) * u ^ 2 := by
    linarith [(le_abs_self _).trans hx]
  refine ⟨integrable_standardizedProduct hr hd, ?_⟩
  rw [cgf_standardizedProduct hr hd]
  have he : (1 - ρ ^ 2 + 2 * ρ ^ 2) * u ^ 2 = t ^ 2 := by
    unfold u
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have h := abs_log_linear_quadratic hρ hb (hu.trans ht)
  rw [he] at h
  exact h.trans (by gcongr)

end ELU
