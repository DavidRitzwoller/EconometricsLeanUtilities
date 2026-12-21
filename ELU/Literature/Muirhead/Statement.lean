/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# A coordinate specialization of Gaussian block regression

Muirhead (1982), Theorem 1.2.11(a), pp. 12–13. The hypothesis on
cross-covariance is equation (15) for a matrix with one selected regressor
per response coordinate. The regressor covariance may be singular.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace ELU

/-- Gaussian regression with the covariance identity for the proposed
coefficients. Independence holds for the full residual and regressor vectors. -/
def GaussianCoordinateRegression (Ω I J : Type*) [MeasurableSpace Ω]
    [Fintype I] [Fintype J] : Prop :=
  ∀ (μ : Measure Ω) (X : I → Ω → ℝ) (Y : J → Ω → ℝ) (k : I → J) (b : I → ℝ),
    HasGaussianLaw (fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) μ →
    (∀ i j, cov[X i, Y j; μ] = b i * cov[Y (k i), Y j; μ]) →
    let R := fun i ω ↦ X i ω - b i * Y (k i) ω
    HasGaussianLaw (fun ω i ↦ R i ω) μ ∧
    IndepFun (fun ω i ↦ R i ω) (fun ω j ↦ Y j ω) μ ∧
    (∀ i, μ[R i] = μ[X i] - b i * μ[Y (k i)]) ∧
    ∀ i l, cov[R i, R l; μ] = cov[X i, X l; μ] - b i * cov[Y (k i), X l; μ]

end ELU
