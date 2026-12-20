/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Root mean square error and approximate bias

The target and the approximation to the signed bias are deterministic.
Square integrability ensures that the integrals represent finite risks.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ}

/-- The mean squared error is the sum of the squared bias and the variance. -/
theorem mse_eq_sq_bias_add_variance (hX : MemLp X 2 μ) (a : ℝ) :
    ∫ ω, (X ω - a) ^ 2 ∂μ = (∫ ω, X ω - a ∂μ) ^ 2 + variance X μ := by
  have h : MemLp (fun ω ↦ X ω - a) 2 μ := hX.sub (memLp_const a)
  have he := variance_eq_sub h
  rw [variance_sub_const hX.aestronglyMeasurable a] at he
  simp only [Pi.pow_apply] at he
  exact (eq_add_of_sub_eq he.symm).trans (add_comm _ _)

/-- The absolute error of approximating root mean squared error by the magnitude
of a signed bias approximation is at most the standard deviation plus the absolute
error of the bias approximation. The constants are both one. -/
theorem abs_rmse_sub_abs_le (hX : MemLp X 2 μ) (a b : ℝ) :
    |Real.sqrt (∫ ω, (X ω - a) ^ 2 ∂μ) - (|b|)| ≤
      Real.sqrt (variance X μ) + |(∫ ω, X ω - a ∂μ) - b| := by
  rw [mse_eq_sq_bias_add_variance hX]
  set m := ∫ ω, X ω - a ∂μ
  have hlow : |m| ≤ Real.sqrt (m ^ 2 + variance X μ) := by
    rw [← Real.sqrt_sq_eq_abs m]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (variance_nonneg X μ))
  have hupp : Real.sqrt (m ^ 2 + variance X μ) ≤ |m| + Real.sqrt (variance X μ) := by
    apply (Real.sqrt_le_left (add_nonneg (abs_nonneg m) (Real.sqrt_nonneg _))).2
    nlinarith [sq_abs m, Real.sq_sqrt (variance_nonneg X μ),
      mul_nonneg (abs_nonneg m) (Real.sqrt_nonneg (variance X μ))]
  have habs := abs_le.mp (abs_abs_sub_abs_le_abs_sub m b)
  exact abs_le.mpr ⟨by linarith [Real.sqrt_nonneg (variance X μ)], by linarith⟩

end ELU
