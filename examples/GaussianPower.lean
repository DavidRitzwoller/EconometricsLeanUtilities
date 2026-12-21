import ELU.Statistics.Selection.GaussianPower

open ELU MeasureTheory ProbabilityTheory

-- A signal of either sign raises power above the null under
-- the accompanying increase in Gaussian variance.
example {v : ℝ} (hv : 0 < v) (δ x : ℝ) :
    (gaussianReal 0 v.toNNReal).real {z | δ ≤ |z|} ≤
      (gaussianReal x (v * (1 + x ^ 2)).toNNReal).real {z | δ ≤ |z|} := by
  have h := gaussianReal_power_mono δ hv (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr (abs_nonneg x)) (abs_nonneg x)
  rw [gaussianReal_tail_abs δ x]
  simpa only [sq_abs, zero_pow (by decide : 2 ≠ 0), add_zero, mul_one] using h
