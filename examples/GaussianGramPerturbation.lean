import ELU.Probability.Gaussian.GramMatrices.Comparison.GaussianGramPerturbation

open ELU Real

-- With scale held fixed at one, changing correlation starts at
-- second order, for any weights and threshold.
example {d : ℕ} (w : Fin d → ℝ) (δ : ℝ) {r L : ℝ} (hr : |r| ≤ 1 / 2) (hL : 1 ≤ L) :
    |gaussianGramTail w δ 1 r - gaussianGramTail w δ 1 0| ≤
      1032 * r ^ 2 * quadraticLevel d L ^ 2 * ((gaussianGramTail w δ 1 0 + exp (-L)) *
        exp (16 * |r| * quadraticLevel d L)) := by
  simpa only [div_one, sub_self, zero_mul, sub_zero, sq_abs] using
    gaussianGramTail_remainder w δ (a := 1) (c := r) (by simp) hr hL
