import ELU.Probability.Gaussian.Arrays.GaussianCopies

open MeasureTheory ProbabilityTheory ELU

-- Arbitrary nonzero mean. Both positions are identical within each copy.
example (m t : ℝ) :
    IndepFun (fun z : ℝ × ℝ ↦ fun _ : Fin 2 ↦ z.2 - t * z.1)
      (fun z ↦ fun _ : Fin 2 ↦ z.1 + t * z.2)
      ((gaussianReal m 1).prod (gaussianReal m 1)) := by
  have hg : HasGaussianLaw (fun x ↦ fun _ : Fin 2 ↦ x) (gaussianReal m 1) :=
    (IsGaussian.hasGaussianLaw_id (μ := gaussianReal m 1)).map
      (ContinuousLinearMap.pi (fun _ : Fin 2 ↦ ContinuousLinearMap.id ℝ ℝ))
  exact gaussian_copies_indep_mix hg t
