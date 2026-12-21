/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module


public import ELU.Probability.Gaussian.Likelihood.DiagonalGaussian

/-!
# Total variation bound in the diagonal coordinates

Devroye, Mehrabian and Reddad, arXiv:1810.08693v7, Theorem 1.1,
the upper bound for centered Gaussians after whitening and rotation.
-/

@[expose] public section
open MeasureTheory Real
namespace ELU

/-- The eigenvalues of the relative covariance are the variances u.
Total variation is expressed as a bound over all measurable events. -/
def GaussianTVUpper (I : Type*) [Fintype I] : Prop :=
  ∀ (u : I → ℝ), (∀ i, 0 < u i) → ∀ A : Set (I → ℝ), MeasurableSet A →
    |(diagonalNormal u).real A - (diagonalNormal 1).real A| ≤
      (3 / 2) * min 1 (√(∑ i, (u i - 1) ^ 2))

end ELU
