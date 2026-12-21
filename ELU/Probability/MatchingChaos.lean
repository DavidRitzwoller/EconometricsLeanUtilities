/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module


public import ELU.Analysis.MatchCoefficient
public import ELU.Analysis.MatchingTrace
public import ELU.Analysis.TensorTransfer
public import ELU.Probability.GaussianCoefficients

/-!
# A Gaussian expansion for the signed perfect matching experiment

On an exponential test, each even chaos extracts a moment of the
matching form. Only the quadratic chaos needs the sharper bound
that uses centering. The input map can be any contraction whose
output has mean zero in each copy.
-/

@[expose] public section
open Finset Real Matrix
open scoped BigOperators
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

variable [DecidableEq D] [DecidableEq I] (R : Type*) [Fintype R] [LinearOrder R]

noncomputable def matchingChaos (j : ℕ) : WhiteL2 K →ₗ[ℝ] ℝ :=
  if j = 1 then matchTrace.comp (projectedChaos C (1 + 1))
  else (matchCoeff R j).comp (projectedChaos C (j + j))

theorem matchingChaos_first (hc : EuclideanBound C 1) (hn : 1 < Fintype.card I) (f : WhiteL2 K) :
    |matchingChaos C R 1 f| ≤
      √((Fintype.card D : ℝ) * Fintype.card I) / (Fintype.card I - 1) * ‖f‖ := by
  have hi : (1 : ℝ) < Fintype.card I := by exact_mod_cast hn
  rw [matchingChaos, ite_eq_left (rfl : (1 : ℕ) = 1), LinearMap.comp_apply]
  exact (matchTrace_bound hn _).trans
    (mul_le_mul_of_nonneg_left (projectedChaos_norm_le C hc _ _) (by positivity))

variable [Nonempty (Pairing R I)]

theorem matchingChaos_wick (hz : ∀ t d, ∑ i, (C *ᵥ t) (d, i) = 0) (t : K → ℝ) (j : ℕ) :
    matchingChaos C R j (wickVector t) =
      (𝔼 e : Pairing R I, matchForm e (C *ᵥ t) ^ j) / j.factorial := by
  by_cases hj : j = 1
  · subst j
    rw [matchingChaos, ite_eq_left (rfl : (1 : ℕ) = 1), LinearMap.comp_apply, projectedChaos_wick,
      matchTrace_mean R _ (hz t)]
    simp only [pow_one]
  · rw [matchingChaos, ite_eq_right hj, LinearMap.comp_apply, projectedChaos_wick,
      matchCoeff_pure]

theorem matchingChaos_bound (hc : EuclideanBound C 1) {j : ℕ} (hj : j ≠ 1) (f : WhiteL2 K) :
    |matchingChaos C R j f| ≤ (√(8 * Fintype.card D)) ^ j * ‖f‖ := by
  rw [matchingChaos, ite_eq_right hj, LinearMap.comp_apply]
  exact (matchCoeff_bound R j _).trans
    (mul_le_mul_of_nonneg_left (projectedChaos_norm_le C hc _ _) (by positivity))

end ELU
