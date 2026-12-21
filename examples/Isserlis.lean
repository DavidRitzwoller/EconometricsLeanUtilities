import ELU.Literature.Isserlis.Theorem

open MeasureTheory ProbabilityTheory ELU Finset

example (Ω I J : Type*) [MeasurableSpace Ω] [Finite I] [LinearOrder J] :
    Isserlis Ω I J := isserlis Ω I J

-- Every position takes the same standard Gaussian draw. Its nth moment
-- counts the perfect pairings of n positions, including n = 0.
example (n : ℕ) :
    (∫ x, x ^ n ∂gaussianReal 0 1) = pairingSum (fun _ _ : Fin n ↦ 1) univ := by
  let μ := gaussianReal 0 1
  have hg : HasGaussianLaw (fun x ↦ fun _ : Unit ↦ x) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map
      (ContinuousLinearMap.pi (fun _ : Unit ↦ ContinuousLinearMap.id ℝ ℝ))
  have hv : cov[fun x ↦ x, fun x ↦ x; μ] = 1 := by
    change cov[id, id; μ] = 1
    rw [covariance_self measurable_id.aemeasurable]
    simp [μ, variance_id_gaussianReal]
  simpa [hv] using isserlis ℝ Unit (Fin n) hg (fun _ ↦ integral_id_gaussianReal)
    univ (fun _ ↦ ())
