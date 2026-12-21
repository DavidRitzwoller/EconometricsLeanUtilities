/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module


public import ELU.Literature.Janson.Statement

/-!
# Even Gaussian covariance contraction

Veraar (2009), Corollary 3.5, equation (3.9), for scalar functions
and finite standard marginal covariances.
-/

@[expose] public section
open MeasureTheory
open scoped RealInnerProductSpace
namespace ELU

/-- Each function is centered, and either function is even up to equality
almost everywhere. Any upper bound on the cross operator norm suffices. -/
def EvenGaussianContraction (Ω I J : Type*) [MeasurableSpace Ω]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] : Prop :=
  ∀ {μ : Measure Ω} {X : Ω → I → ℝ} {Y : Ω → J → ℝ} {S : Matrix I J ℝ}
    (h : StandardCoupling μ X Y S) (f : WhiteL2 I) (g : WhiteL2 J),
    ⟪wickVector (0 : I → ℝ), f⟫ = 0 → ⟪wickVector (0 : J → ℝ), g⟫ = 0 →
    whiteReflection I f = f ∨ whiteReflection J g = g →
    ∀ r : ℝ, 0 ≤ r → EuclideanBound S r →
      |⟪gaussianPullback h.fst f, gaussianPullback h.snd g⟫| ≤ r ^ 2 * ‖f‖ * ‖g‖

end ELU
