/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.SpectralLower
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Sums of bounded symmetric covariance perturbations

The coefficients are scaled by θ, with each unsigned weight at
most one. The estimates hold for repeated or overlapping layers.
-/

@[expose] public section
open Matrix Finset Function
namespace ELU

variable {J E I : Type*} [Fintype J] [DecidableEq I]
  (A : E → Matrix I I ℝ) (θ : ℝ) (w : J → ℝ) (v : J → E)

noncomputable def layerCov : Matrix I I ℝ := 1 + ∑ j, (θ * w j) • A (v j)

theorem layerCov_hermitian (ha : ∀ e, (A e).IsHermitian) :
    (layerCov A θ w v).IsHermitian := by
  refine isHermitian_one.add ?_
  rw [IsHermitian, conjTranspose_sum]
  exact sum_congr rfl fun j _ ↦ ((ha _).smul (star_trivial (θ * w j))).eq

theorem layerCov_update [DecidableEq J] (i : J) (x : ℝ) (e : E) :
    layerCov A θ (update w i x) (update v i e) =
      layerCov A θ (update w i 0) v + (θ * x) • A e := by
  unfold layerCov
  rw [← Finset.sum_erase_add _ _ (mem_univ i),
    ← Finset.sum_erase_add univ (fun j ↦ (θ * update w i 0 j) • A (v j)) (mem_univ i)]
  simp only [update_self, mul_zero, zero_smul, add_zero]
  rw [add_assoc]
  congr 2
  refine sum_congr rfl fun j hj ↦ ?_
  simp only [update_of_ne (mem_erase.mp hj).1]

variable [Fintype I]

theorem layerCov_quadratic (z : I → ℝ) :
    z ⬝ᵥ (layerCov A θ w v *ᵥ z) =
      (∑ i, z i ^ 2) + ∑ j, (θ * w j) * (z ⬝ᵥ (A (v j) *ᵥ z)) := by
  simp only [layerCov, add_mulVec, one_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, sq]

theorem layerCov_bounds (ha : ∀ e (z : I → ℝ), |z ⬝ᵥ (A e *ᵥ z)| ≤ ∑ i, z i ^ 2)
    (hθ : 0 ≤ θ) (hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1) (z : I → ℝ) :
    |z ⬝ᵥ (layerCov A θ w v *ᵥ z) - (∑ i, z i ^ 2)| ≤
      Fintype.card J * θ * (∑ i, z i ^ 2) := by
  rw [layerCov_quadratic, add_sub_cancel_left, mul_assoc]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun j _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (mul_nonneg hθ (hw j).1)]
  exact mul_le_mul (mul_le_of_le_one_right hθ (hw j).2) (ha _ z) (abs_nonneg _) hθ

theorem layerCov_lower (hh : ∀ e, (A e).IsHermitian)
    (ha : ∀ e (z : I → ℝ), |z ⬝ᵥ (A e *ᵥ z)| ≤ ∑ i, z i ^ 2)
    (hθ : 0 ≤ θ) (hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1) :
    SpectralLower (layerCov A θ w v) (1 - Fintype.card J * θ) := by
  refine ⟨layerCov_hermitian A θ w v hh, fun z ↦ ?_⟩
  rw [← real_quadratic_apply, star_trivial]
  linarith only [(abs_le.mp (layerCov_bounds A θ w v ha hθ hw z)).1]

theorem SpectralLower.sub_identity_psd {M : Matrix I I ℝ} {c b : ℝ} (h : SpectralLower M c)
    (hb : b ≤ c) : (M - b • (1 : Matrix I I ℝ)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (h.hermitian.sub (isHermitian_one.smul (star_trivial _))) fun z ↦ ?_
  have ht := (h.mono hb).bound z
  rw [← real_quadratic_apply, star_trivial] at ht
  rw [star_trivial, sub_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  simpa only [dotProduct, sq] using ht

end ELU
