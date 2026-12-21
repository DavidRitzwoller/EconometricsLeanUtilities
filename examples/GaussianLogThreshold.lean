import ELU.Asymptotics.Rates.GaussianLogThreshold
import Mathlib.Tactic.NormNum

open ELU MeasureTheory ProbabilityTheory Real Filter
open scoped Topology

-- A standard normal at a diverging logarithmic threshold, with
-- a cubic upper bound in the baseline v.
example (v : ℝ) (hv : 0 < v) (hv' : v ≤ 1) :
    (gaussianReal 0 1).real {x | √6 * √(log v⁻¹) ≤ |x|} ≤ 2 * v ^ 3 := by
  have he := gaussian_abs_log_threshold (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1))
    integral_id_gaussianReal (C := 1) (w := 1) zero_lt_one zero_lt_one hv hv'
    (by norm_num : (0 : ℝ) < 3) (by simp [variance_id_gaussianReal])
  norm_num at he ⊢
  exact he

-- A reciprocal exponential and third-order errors are negligible at
-- quadratic order for v equal to the reciprocal sample size.
example {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, exp (-(1 / 4) / (1 / ((n : ℝ) + 1))) +
      3 * (1 / ((n : ℝ) + 1)) ^ 3 ≤ ε * (1 / ((n : ℝ) + 1)) ^ 2 := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := higher_power_exp_bound (fun n ↦ by positivity) (ht.const_div_atTop 1)
    (by norm_num : (0 : ℝ) < 1 / 4) 2 3 hε
  norm_num at h ⊢
  exact h
