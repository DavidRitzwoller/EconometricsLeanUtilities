/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.TensorProducts.TensorTransfer
public import ELU.Probability.Gaussian.Chaos.GaussianCoefficients

/-!
# Gaussian chaos coefficients after a linear contraction
-/

@[expose] public section
open Matrix
namespace ELU

variable {K D I : Type*} [Fintype K] [Fintype I] [Fintype D]

theorem gaussianCoeff_norm_le (j : ℕ) (f : WhiteL2 K) :
    ‖gaussianCoeff K j f‖ ≤ ‖f‖ :=
  (lp.norm_apply_le_norm (by norm_num) (gaussianTransform K f) j).trans_eq
    ((gaussianTransform K).norm_map f)

variable (C : Matrix (D × I) K ℝ)

noncomputable def projectedChaos (j : ℕ) : WhiteL2 K →ₗ[ℝ] WordSpace (D × I) j :=
  (tensorPowerMap C j).toLinearMap.comp (gaussianCoeff K j).toLinearMap

theorem projectedChaos_wick (t : K → ℝ) (j : ℕ) :
    projectedChaos C j (wickVector t) = purePower (C *ᵥ t) j := by
  change tensorPowerMap C j (gaussianCoeff K j (wickVector t)) = _
  rw [gaussianCoeff_wick]
  exact wordMatrix_purePower C t j

theorem projectedChaos_norm_le (hc : EuclideanBound C 1) (j : ℕ) (f : WhiteL2 K) :
    ‖projectedChaos C j f‖ ≤ ‖f‖ := by
  have h := tensorPowerMap_le hc zero_le_one j (gaussianCoeff K j f)
  rw [one_pow, one_mul] at h
  exact h.trans (gaussianCoeff_norm_le _ _)

end ELU
