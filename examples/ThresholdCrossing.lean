import ELU.Statistics.Selection.ThresholdCrossing
import ELU.Probability.Gaussian.Concentration.GaussianBand
import Mathlib.Tactic.Ring

open ELU MeasureTheory ProbabilityTheory
open scoped symmDiff

-- Bounded rounding error, possibly depending on the observation.
-- The relative term uses the original Gaussian exceedance probability.
example (δ : ℝ) {w : ℝ} (hw : 0 < w) (Y : ℝ → ℝ) (hy : ∀ x, |Y x - x| ≤ w) :
    (gaussianReal 0 1).real ({x | δ ≤ |Y x|} ∆ {x | δ ≤ |x|}) ≤
      (gaussianReal 0 1).real {x | δ ≤ |x|} / 2 + 1224 * w ^ 2 := by
  have hb := gaussian_absolute_band 0 δ (v := 1) zero_lt_one hw (α := 1/16)
    (by norm_num) (q := 3 * w) (by simp)
  rw [Real.toNNReal_one] at hb
  have he := relative_threshold_crossing (μ := gaussianReal 0 1) (X := id) (Y := Y)
    (Z := id) (δ := δ) (a := δ) (b := δ) (w := w) (q := 3 * w)
    (α := 1/16) (ε := 0) (by norm_num) (by norm_num) le_rfl
    (by simp [show ∀ x, ¬w < |Y x - x| from fun x ↦ not_lt_of_ge (hy x)])
    (by simp [not_lt.mpr hw.le]) (by simpa only [id_eq, add_zero] using hb)
  exact (he.trans (min_le_right _ _)).trans_eq (by simp only [id_eq]; ring)
