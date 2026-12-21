import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ELU.Analysis.Inequalities.ParameterPerturbation
import ELU.Analysis.Inequalities.WeightedRemainder

open ELU MeasureTheory Real

-- The two first-order changes cancel, including when one variance vanishes.
theorem symmetric_geometric_error {x : ℝ} (h : |x| ≤ 1) :
    |√((1 + x) * (1 - x)) - 1| ≤ 8 * x ^ 2 := by
  have hu := geometric_mean_remainder (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (u := 1) (v := 1) (R := |x|) (by simp) (by simp)
    (by linarith [(abs_le.mp h).1] : 0 ≤ 1 + x) (by linarith [(abs_le.mp h).2] : 0 ≤ 1 - x)
    (by simp) (by simp)
  simpa using hu

-- Nonzero covariance and the second variance change together.
example {x : ℝ} (h : |x| ≤ 1 / 4) :
    |√(1 + x) - 1| + |(1 / 2 + x) / √(1 + x) - 1 / 2| ≤ 17 * |x| := by
  simpa using scale_correlation_change (D := 0) (u := 1) (v := 1) (x := 1) (y := 1 + x)
    (r := 1 / 2) (t := 1 / 2 + x) (by norm_num) h (by simp) (by simp) (by simp)
    (by simp) (by norm_num) (by simp)

-- A random second-order error multiplied by its own argument.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (h : AllMoments μ X) (hb : ∀ ω, |X ω| ≤ 1) :
    (∫ ω, |X ω| * |√((1 + X ω) * (1 - X ω)) - 1| ∂μ) ≤
      8 * ∫ ω, |X ω| * X ω ^ 2 ∂μ := by
  have he (ω) : |√((1 + X ω) * (1 - X ω)) - 1| ≤ 0 * X ω + 8 * X ω ^ 2 := by
    simpa using symmetric_geometric_error (hb ω)
  simpa only [zero_mul, zero_add] using weighted_remainder_le h h he
