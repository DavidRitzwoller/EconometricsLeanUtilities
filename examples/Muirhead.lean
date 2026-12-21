import ELU.Literature.Muirhead.Theorem
import ELU.Probability.Gaussian.Arrays.GaussianProduct

open MeasureTheory ProbabilityTheory ELU

example (Ω I J : Type*) [MeasurableSpace Ω] [Fintype I] [Fintype J] :
    GaussianCoordinateRegression Ω I J := muirhead_coordinateRegression Ω I J

-- Both regressor coordinates are the same Gaussian draw, so the regressor
-- covariance is singular. Subtraction recovers the other independent draw.
example :
    IndepFun (fun x : Fin 2 → ℝ ↦ fun _ : Unit ↦ x 1)
      (fun x ↦ fun _ : Fin 2 ↦ x 0) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  let μ := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  have : IsGaussian μ := isGaussian_pi _
  let A : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let B : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have h : HasGaussianLaw (fun x ↦ (fun _ : Unit ↦ x 0 + x 1, fun _ : Fin 2 ↦ x 0)) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map
      ((ContinuousLinearMap.pi (fun _ : Unit ↦ A + B)).prod
        (ContinuousLinearMap.pi (fun _ : Fin 2 ↦ A)))
  have hx (i : Fin 2) : MemLp (fun x ↦ x i) 2 μ :=
    ((IsGaussian.hasGaussianLaw_id (μ := μ)).map
      (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ)).memLp_two
  have he := muirhead_coordinateRegression (Fin 2 → ℝ) Unit (Fin 2) μ
    (fun _ x ↦ x 0 + x 1) (fun _ x ↦ x 0) (fun _ ↦ 0) (fun _ ↦ 1) h
  have hc (i : Unit) (j : Fin 2) :
      cov[fun x ↦ x 0 + x 1, fun x ↦ x 0; μ] =
        1 * cov[fun x ↦ x 0, fun x ↦ x 0; μ] := by
    erw [covariance_add_left (hx 0) (hx 1) (hx 0)]
    simp [μ, covariance_standardGaussian_pi]
  simpa using (he hc).2.1
