import ELU.Probability.Gaussian.QuadraticForms.QuadraticBlock

open ELU MeasureTheory ProbabilityTheory Finset Matrix

-- For independent columns the contraction removes all off-diagonal
-- terms, even for the squared deviations.
example {m : ℕ} {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} {X : Ω → Fin m → I → ℝ} {A M : Matrix I I ℝ}
    (h : GaussianArray μ X M 1) (hm : M.PosSemidef) (ha : A.IsHermitian)
    (i j : Fin m) (hn : i ≠ j) :
    cov[fun ω ↦ quadraticDeviation A M (X ω i) ^ 2,
      fun ω ↦ quadraticDeviation A M (X ω j) ^ 2; μ] = 0 := by
  have ht := h.quadratic_square_covariance ha hm Matrix.PosSemidef.one i j
    (Matrix.one_apply_eq _) (Matrix.one_apply_eq _)
  simpa [Matrix.one_apply, hn] using ht

-- Within a block of m independent columns the expected shortfall
-- below half the theoretical variance is at most 17/m times it.
example {m : ℕ} {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} {X : Ω → Fin m → I → ℝ} {A M : Matrix I I ℝ}
    (h : GaussianArray μ X M 1) (hm : M.PosSemidef) (ha : A.IsHermitian)
    (hn : 0 < m) :
    (∫ ω, max 0 (quadraticVariance A M / 2 -
      sampleSpread (fun i ↦ quadraticValue A (X ω i))) ∂μ) ≤ 17 / m * quadraticVariance A M := by
  have hs : (∑ i, ∑ j, (1 : Matrix (Fin m) (Fin m) ℝ) i j ^ 2) ≤ (m : ℝ) * 1 := by
    simp [Matrix.one_apply, ite_pow]
  simpa using (h.quadratic_block hm ha Matrix.PosSemidef.one
    (fun i ↦ Matrix.one_apply_eq i) hs hn).2
