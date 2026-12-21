import ELU.Probability.Gaussian.Arrays.GaussianArrayParameter
import ELU.Probability.Distributions.EventCovarianceRange

open ELU Matrix

-- One of the two rows can have variance zero.
example (δ : ℝ) : Measurable (fun t : ℝ ↦
    weightedGramCov (1 : Unit → ℝ) δ (diagonal ![1, t ^ 2]) 0 1 0 0) := by
  apply measurable_weightedGramCov (A := fun t : ℝ ↦ diagonal ![1, t ^ 2])
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
    fun_prop
  · intro t
    exact PosSemidef.diagonal (by intro i; fin_cases i <;> simp [sq_nonneg])

-- The same bound covers two different singularities.
example (δ : ℝ) :
    |weightedGramCov (1 : Unit → ℝ) δ (diagonal ![1, 0]) 0 0 0 0 -
      weightedGramCov (1 : Unit → ℝ) δ (diagonal ![0, 1]) 0 0 0 0| ≤ 1 :=
  weightedGramCov_sub_le_one _ _ _ _ _ _ _ _
