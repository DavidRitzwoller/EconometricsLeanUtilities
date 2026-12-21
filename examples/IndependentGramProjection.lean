import ELU.Statistics.Covariance.IndependentGramProjection
import ELU.Algebra.Projections.ResidualComplement

open ELU MeasureTheory ProbabilityTheory Matrix

-- The centered regressor is random, with no distributional assumption
-- beyond independence of the array and almost sure nondegeneracy.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n d : ℕ} (hn : 0 < n)
    {Z : Ω → Fin d → Fin n → ℝ} {Y : Ω → Fin n → ℝ} (h : GaussianArray μ Z 1 1)
    (hy : Measurable Y) (hi : IndepFun Y Z μ)
    (hx : ∀ᵐ x ∂μ.map Y, (∑ i, x i) = 0 ∧ 0 < ∑ i, x i ^ 2) :
    (∫ ω, empiricalMSE
      (meanRowGram (mixRows (Matrix.of (residualWeight (Y ω))) (Z ω)))
      (meanRowGram (Z ω)) ∂μ) ≤
      18 * (d * (n : ℝ) + ((d : ℝ) ^ 2 + d)) / ((d : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
  have ha : EuclideanBound (1 : Matrix (Fin n) (Fin n) ℝ) 1 := fun x ↦ by simp
  have hp (i j : Fin n) : Measurable (fun x ↦ Matrix.of (residualWeight x) i j) := by
    simp only [Matrix.of_apply, residualWeight]
    fun_prop
  have ht : 0 ≤ (1 : Matrix (Fin n) (Fin n) ℝ).trace := by simp
  have hb := (h.empiricalMSE_projection (P := fun x ↦ Matrix.of (residualWeight x))
    (r := 2) hy.aemeasurable hi hp ha zero_le_one ht
    (hx.mono fun _ hh ↦ ⟨residualComplement_bound hh.1 hh.2,
      (residualComplement_sum_sq hn hh.1 hh.2).le⟩)).2
  refine hb.trans_eq ?_
  simp [Matrix.trace, Matrix.one_apply]
  ring
