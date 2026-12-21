import ELU.Probability.Gaussian.GramMatrices.GramBlockMarginals

open ELU Matrix Finset

-- A single column with two uncorrelated rows.
example (δ : ℝ) :
    |weightedGramCov (1 : Fin 1 → ℝ) δ 1 (0 : Fin 2) 1 1 0| ≤
      gaussianGramTail (1 : Fin 1 → ℝ) δ 1 0 := by
  simpa using abs_weightedGramCov_le_tail (I := Fin 2) PosSemidef.one
    (1 : Fin 1 → ℝ) δ 0 1 1 0
