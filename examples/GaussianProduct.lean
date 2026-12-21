import ELU.Probability.Gaussian.Arrays.GaussianProduct

open MeasureTheory ProbabilityTheory ELU

-- Nested products give independent Gaussian columns, including when
-- some of the individual Gaussian distributions are point masses.
example (m : Fin 3 → Fin 5 → ℝ) (v : Fin 3 → Fin 5 → NNReal) :
    IsGaussian (Measure.pi fun j ↦ Measure.pi fun i ↦ gaussianReal (m j i) (v j i)) := by
  have : ∀ j, IsGaussian (Measure.pi fun i ↦ gaussianReal (m j i) (v j i)) :=
    fun _ ↦ isGaussian_pi _
  exact isGaussian_pi _

example : cov[fun x ↦ x 1, fun x ↦ x 2; Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 1)] = 0 := by
  rw [covariance_standardGaussian_pi, ite_eq_right (by decide)]

example : cov[fun x ↦ x 1, fun x ↦ x 1; Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 1)] = 1 := by
  rw [covariance_standardGaussian_pi, ite_eq_left rfl]
