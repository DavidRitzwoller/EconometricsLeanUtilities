/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module


public import ELU.Probability.Gaussian.CharacteristicFunctions.QuadraticDeterminant
public import ELU.Algebra.Matrices.QuadraticSpectrum

/-!
# Characteristic function of a Gaussian quadratic form

Muirhead, proof of Theorem 1.4.2, equation (1), in the centered case.
The frequency is included in the coefficient matrix. Squaring gives
a polynomial identity without a branch choice.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix
namespace ELU

def GaussianQuadraticTransform (Ω I : Type*) [MeasurableSpace Ω] [Fintype I]
    [DecidableEq I] : Prop :=
  ∀ {μ : Measure Ω} {X : Ω → I → ℝ} {M A : Matrix I I ℝ},
    GaussianVector μ X M → M.PosSemidef → A.IsHermitian →
    (∫ ω, Complex.exp (Complex.I * (quadraticValue A (X ω) : ℂ)) ∂μ) ^ 2 *
      quadraticDet M A = 1

end ELU
