/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.SpectralLower
import Mathlib.Tactic.Ring

/-!
# Splitting off a scalar covariance from each marginal
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {A A' : Matrix I I ℝ}
  {B : Matrix J J ℝ} {R : Matrix I J ℝ} {a c b : ℝ}

theorem SpectralLower.sub_scalar [Fintype I] (h : SpectralLower A c) (a : ℝ) :
    SpectralLower (A - a • (1 : Matrix I I ℝ)) (c - a) := by
  refine ⟨h.hermitian.sub (isHermitian_one.smul (star_trivial a)), fun x ↦ ?_⟩
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, sub_mul,
    sum_sub_distrib, Matrix.one_apply, mul_ite, ite_mul, zero_mul, mul_zero,
    mul_one, sum_ite_eq, mem_univ, ite_true]
  refine (sub_le_sub (h.bound x) (le_refl (a * ∑ i, x i ^ 2))).trans_eq ?_
  rw [Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun i _ ↦ by ring

theorem SpectralLower.split_margins [Fintype I] [Fintype J]
    (h : SpectralLower (pairedCov A B R) c) (a : ℝ) :
    SpectralLower (pairedCov (A - a • (1 : Matrix I I ℝ))
      (B - a • (1 : Matrix J J ℝ)) R) (c - a) := by
  have he : pairedCov (A - a • (1 : Matrix I I ℝ)) (B - a • (1 : Matrix J J ℝ)) R =
      pairedCov A B R - a • (1 : Matrix (I ⊕ J) (I ⊕ J) ℝ) := by
    ext (i|i) (j|j) <;> simp [pairedCov, Matrix.one_apply]
  rw [he]
  exact h.sub_scalar a

/-- The direction of the independent component for a prescribed change
from A to A'. -/
noncomputable def noiseDirection (a : ℝ) (A A' : Matrix I I ℝ) := a⁻¹ • (A' - A)

omit [DecidableEq I] in
theorem noiseDirection_hermitian (ha : A.IsHermitian) (ha' : A'.IsHermitian) (a : ℝ) :
    (noiseDirection a A A').IsHermitian :=
  (ha'.sub ha).smul (star_trivial _)

omit [DecidableEq I] in
theorem noiseDirection_entries (ha : 0 < a) (he : ∀ i j, |A' i j - A i j| ≤ b) (i j : I) :
    |noiseDirection a A A' i j| ≤ b / a := by
  rw [noiseDirection, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, abs_mul,
    abs_of_pos (inv_pos.mpr ha), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (he i j) (inv_nonneg.mpr ha.le)

theorem noiseDirection_restore (ha : 0 < a) (A A' : Matrix I I ℝ) :
    A - a • (1 : Matrix I I ℝ) + a • (1 + noiseDirection a A A') = A' := by
  rw [smul_add, noiseDirection, smul_inv_smul₀ ha.ne']
  abel

end ELU
