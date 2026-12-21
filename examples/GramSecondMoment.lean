import ELU.Probability.Gaussian.GramMatrices.GramProjection

open ELU Matrix MeasureTheory

-- For identity row and column covariance the diagonal of the expected
-- matrix square is d(n + d + 1), including the coinciding row and column.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n d : ℕ}
    {X : Ω → Fin d → Fin n → ℝ} (h : GaussianArray μ X 1 1) (i : Fin n) :
    (∫ ω, ∑ k, rowGram (X ω) i k * rowGram (X ω) k i ∂μ) =
      d * ((n : ℝ) + d + 1) := by
  rw [h.rowGram_second_moment]
  simp [Matrix.one_apply, Matrix.trace]
  ring
