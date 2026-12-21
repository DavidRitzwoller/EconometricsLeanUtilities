import ELU.Probability.Gaussian.Arrays.GaussianAtomless
import ELU.Probability.Gaussian.Arrays.GaussianProduct

open MeasureTheory ProbabilityTheory ELU

-- Perfectly correlated factors. Each square is atomless, and the sum
-- of the squares of independent standard Gaussians has no atoms.
example (d : ℕ) (a : ℝ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin (d + 1) ↦ gaussianReal 0 1), ∑ i, x i * x i ≠ a := by
  let ν := fun _ : Fin (d + 1) ↦ gaussianReal 0 1
  let X := fun i (x : Fin (d + 1) → ℝ) ↦ x i
  have hi : iIndepFun X (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hi' := hi.comp (fun _ x ↦ x * x) (by fun_prop)
  refine ae_sum_ne_of_indep (X := fun i x ↦ X i x * X i x)
    (by unfold X; fun_prop) hi' 0 ?_ a
  have h := measurePreserving_eval ν 0
  have hg : HasGaussianLaw (X 0) (Measure.pi ν) := h.hasLaw.hasGaussianLaw
  have hpair : HasGaussianLaw (fun x ↦ (X 0 x, X 0 x)) (Measure.pi ν) :=
    hg.map ((ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ))
  have hm : (Measure.pi ν)[X 0] = 0 := by
    unfold X ν; rw [integral_eval, integral_id_gaussianReal]
  have hv : 0 < Var[X 0; Measure.pi ν] := by
    rw [← covariance_self hg.aemeasurable]
    simp [X, ν, covariance_standardGaussian_pi]
  exact gaussian_ae_mul_ne hpair hm hm hv hv
