import ELU.Analysis.Inequalities.LogSquareBound
import Mathlib.Tactic.NormNum

open ELU Real Filter

-- At a baseline exponentially small in the dimension the squared log
-- can be bounded directly by the value at the splitting point.
example {d : ℝ} (hd : 2 ≤ d) :
    exp (-(2 * d)) ^ (3 / 2 : ℝ) * log (exp (-(2 * d)))⁻¹ ^ 2 ≤ d ^ 2 * exp (-d) := by
  apply rpow_log_sq_le_exp (exp_pos _) (by norm_num) hd
  rw [log_inv, log_exp, neg_neg]
  linarith

-- No lower bound on the ratio of dimension to log inverse is needed.
example : ∀ᶠ d : ℕ in atTop, ∀ v : ℝ, 0 < v → v ≤ 1 →
    v * log v⁻¹ ^ 2 ≤ (d : ℝ) * v * log v⁻¹ + 1 / √d := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually eventually_rpow_log_sq_le]
    with d h v hv hv'
  simpa only [rpow_one] using h hv hv' (le_refl 1)
