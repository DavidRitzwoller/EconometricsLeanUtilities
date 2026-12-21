/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module


public import ELU.Probability.Gaussian.Chaos.GaussianCoefficients
public import ELU.Probability.Gaussian.Chaos.StandardCoupling
public import ELU.Algebra.TensorProducts.TensorTransfer

/-!
# Gaussian chaos transfer

Janson, Gaussian Hilbert Spaces (1997), Theorems 2.6, 4.5 and 4.9.
Real scalar functions on two finite standard Gaussian spaces.
-/

@[expose] public section
open MeasureTheory
open scoped RealInnerProductSpace
namespace ELU

/-- Realize a square-integrable function on the common space. -/
noncomputable def gaussianPullback {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → I → ℝ} (h : MeasurePreserving X μ (whiteGaussian I)) :
    WhiteL2 I →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ X h

/-- The series includes degree zero. The coefficients use the symmetric
tensors in the full word coordinates. The bound holds for any upper
bound on the operator norm of the cross-covariance. -/
def GaussianChaosTransfer (Ω I J : Type*) [MeasurableSpace Ω]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] : Prop :=
  ∀ {μ : Measure Ω} {X : Ω → I → ℝ} {Y : Ω → J → ℝ} {S : Matrix I J ℝ}
    (h : StandardCoupling μ X Y S) (f : WhiteL2 I) (g : WhiteL2 J),
    HasSum (fun m ↦ ‖gaussianCoeff I m f‖ ^ 2) (‖f‖ ^ 2) ∧
    HasSum (fun m ↦ ‖gaussianCoeff J m g‖ ^ 2) (‖g‖ ^ 2) ∧
    HasSum (fun m ↦ ⟪gaussianCoeff I m f, tensorPowerMap S m (gaussianCoeff J m g)⟫)
      ⟪gaussianPullback h.fst f, gaussianPullback h.snd g⟫ ∧
    ∀ r : ℝ, 0 ≤ r → EuclideanBound S r → ∀ (m : ℕ) (x : WordSpace J m),
      ‖tensorPowerMap S m x‖ ≤ r ^ m * ‖x‖

end ELU
