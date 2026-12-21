import ELU.Algebra.Matrices.CovarianceEntries

open ELU Matrix

-- The constant lower bound one for the identity forces all off-diagonal
-- entries to vanish. This uses the quadratic lower bound directly.
example {n : ℕ} (i j : Fin n) (h : i ≠ j) : |(1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 0 := by
  have hl (x : Fin n → ℝ) : (1 : ℝ) * (∑ r, x r ^ 2) ≤
      ∑ r, ∑ k, x r * (1 : Matrix (Fin n) (Fin n) ℝ) r k * x k := by
    simp [Matrix.one_apply, mul_ite, ite_mul, sq]
  simpa only [Matrix.one_apply_eq, show ((1 : ℝ) + 1) / 2 - 1 = 0 by norm_num] using
    covariance_abs_le_of_lower isHermitian_one hl h

example {t : ℝ} (ht : |t| ≤ 1) :
    |(1 + t) * (1 - t) + t ^ 2 - (1 + (0 : ℝ) ^ 2)| ≤ 6 * |t| :=
  product_variance_factor_error (by norm_num) (by simp) (by simp) (by simp) ht
