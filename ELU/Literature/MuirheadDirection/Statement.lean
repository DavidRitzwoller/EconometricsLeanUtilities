/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianVector
public import ELU.Probability.Gaussian.Moments.UnitDirection

/-!
# Rank-one moments of the direction of a projected Gaussian

Muirhead (1982), Theorems 1.5.6 and 1.5.7(ii), specialized to a
Gaussian vector in the range of an orthogonal projection. The product
is the raw moment of the beta variable in the rank-one case.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset Real
open scoped Matrix
namespace ELU

/-- Even moments of a linear functional of the direction in a subspace
with orthogonal projector P. The trace is the dimension of the subspace. -/
def GaussianDirectionMoments (Ω I : Type*) [MeasurableSpace Ω] [Fintype I] : Prop :=
  ∀ {μ : Measure Ω} {X : Ω → I → ℝ} {P : Matrix I I ℝ}, GaussianVector μ X P →
    Pᵀ = P → P * P = P → 0 < ∑ i, P i i → ∀ (v : I → ℝ) (q : ℕ),
      (∫ ω, (v ⬝ᵥ unitDirection (X ω)) ^ (2 * q) ∂μ) =
        (v ⬝ᵥ (P *ᵥ v)) ^ q *
          ∏ j ∈ range q, (2 * (j : ℝ) + 1) / ((∑ i, P i i) + 2 * j)

end ELU
