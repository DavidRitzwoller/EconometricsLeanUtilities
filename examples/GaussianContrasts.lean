import ELU.Probability.Gaussian.Arrays.GaussianContrasts
import ELU.Algebra.Projections.ResidualCovariance
import ELU.Probability.Gaussian.Arrays.GaussianProduct
import Mathlib.Tactic.NormNum

open ELU MeasureTheory ProbabilityTheory Matrix

-- Three independent measurements give a nonzero projection row at every index.
example : ∀ᵐ x ∂Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 1),
    0 < (∑ i, center x i ^ 2) ∧ ∀ i, residualWeight (center x) i ≠ 0 := by
  let μ := Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 1)
  have : IsGaussian μ := isGaussian_pi _
  have h := gaussian_ae_injective (IsGaussian.hasGaussianLaw_id (μ := μ))
    (A := 1) (fun i j ↦ by simp [μ, covariance_standardGaussian_pi, Matrix.one_apply]) PosDef.one
  exact h.mono fun _ hx ↦ center_projection_nonzero (by decide) hx

-- The exact quadratic form identity evaluates the minimum at the negative
-- cross term even when the auxiliary block is not diagonal.
example (B : Matrix (Fin 4) (Fin 4) ℝ) (hs : B.IsHermitian) (hd : B 0 0 = 1)
    (x : Fin 3 → ℝ) :
    let y : Fin 4 → ℝ := Fin.cons (-(∑ j, B 0 j.succ * x j)) x
    ∑ i, ∑ k, y i * B i k * y k =
      ∑ i, ∑ k, x i * residualCov B 0 Fin.succ i k * x k := by
  simpa using residualCov_quadratic hs hd (-(∑ j, B 0 j.succ * x j)) x
