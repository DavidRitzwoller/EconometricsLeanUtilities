import ELU.Probability.Gaussian.Comparison.GramCovarianceContraction

open ELU Matrix Finset

-- A diagonal energy and a weighted inner product on other rows.
-- Their covariance vanishes also when k and l are the same row.
example {I : Type*} [Fintype I] [DecidableEq I] (i k l : I) (hik : i ≠ k)
    (hil : i ≠ l) {d : ℕ} (w : Fin d → ℝ) (δ : ℝ) :
    weightedGramCov w δ (1 : Matrix I I ℝ) i i k l = 0 := by
  have h (x : I → ℝ) :
      1 * (∑ a, x a ^ 2) ≤ ∑ a, ∑ b, x a * (1 : Matrix I I ℝ) a b * x b := by
    simp [Matrix.one_apply, mul_ite, ite_mul, sq]
  have he := weightedGramCov_diagonal Matrix.PosDef.one zero_lt_one h w δ i k l
  simpa [Matrix.one_apply, hik, hil] using he
