import ELU.Probability.Gaussian.Arrays.GaussianRotation
import ELU.Probability.Gaussian.Arrays.GaussianGram
import ELU.Statistics.Regression.GaussianRegression
import ELU.Probability.Gaussian.Arrays.GaussianCentering
import ELU.Probability.Gaussian.Arrays.GaussianProduct

open ELU MeasureTheory ProbabilityTheory Matrix

namespace ReplicatedRows

-- Each of three independent standard Gaussians is measured twice.
-- The row covariance has rank one. The column factor is nonsingular.
noncomputable def P := Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 1)

def X (ω : Fin 3 → ℝ) (j : Fin 3) (_ : Fin 2) : ℝ := ω j

def A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1

theorem model : GaussianArray P X A 1 := by
  have : IsGaussian P := isGaussian_pi _
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun _ ↦
      ContinuousLinearMap.proj j
  refine ⟨(IsGaussian.hasGaussianLaw_id (μ := P)).map L, ?_, ?_⟩
  · intro j i
    unfold X P
    rw [integral_eval, integral_id_gaussianReal]
  · intro j l i k
    simp [X, P, covariance_standardGaussian_pi, A, Matrix.one_apply]

example (a : ℝ) : ∀ᵐ ω ∂P, ∑ j, X ω j 0 * X ω j 1 ≠ a := by
  have hb : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef := PosDef.one
  exact model.gram_ae_ne hb.1 ⟨0, hb.eigenvalues_pos 0⟩
    (by simp [A]) (by simp [A]) a

example : IndepFun (fun ω ↦ regressCols 1 0 (Fin.succ : Fin 2 → Fin 3) (X ω))
    (fun ω ↦ X ω 0) P :=
  (model.regress 0 Fin.succ (by simp) (by simp [Matrix.one_apply])).2

example : ∃ G : (Fin 3 → ℝ) → Fin 3 → Fin 2 → ℝ, GaussianArray P G A 1 ∧
    iIndepFun (fun j ω ↦ G ω j) P ∧
    ∀ ω i k, ∑ j, X ω j i * X ω j k =
      ∑ j, (PosDef.one (n := Fin 3) (R := ℝ)).1.eigenvalues j * (G ω j i * G ω j k) :=
  model.weighted_gram PosDef.one

end ReplicatedRows
