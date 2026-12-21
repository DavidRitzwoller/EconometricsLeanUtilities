import ELU.Probability.Gaussian.QuadraticForms.GaussianQuadraticFourth
open ELU MeasureTheory ProbabilityTheory Matrix

-- A difference of squared lengths needs no positivity assumption on
-- the matrix of the contrast. Its variance controls the fourth moment.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Fin 2 → ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : GaussianVector μ Z M) (hm : M.PosSemidef) (he : M 0 0 = M 1 1) :
    (∫ ω, (Z ω 0 ^ 2 - Z ω 1 ^ 2) ^ 4 ∂μ) ≤
      15 * Var[fun ω ↦ Z ω 0 ^ 2 - Z ω 1 ^ 2; μ] ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
  have ha : A.IsHermitian := isHermitian_diagonal _
  have ht : (A * M).trace = 0 := by
    simp [A, trace, Matrix.mul_apply, Fin.sum_univ_two, he]
  have hq (x : Fin 2 → ℝ) : quadraticValue A x = x 0 ^ 2 - x 1 ^ 2 := by
    simp [A, quadraticValue, Fin.sum_univ_two, sq, sub_eq_add_neg]
  have hh := h.quadratic_fourth hm ha
  rw [← h.quadratic_variance A (fun i j ↦ ha.apply j i) (fun i j ↦ hm.1.apply j i)] at hh
  simpa only [ht, sub_zero, hq] using hh
