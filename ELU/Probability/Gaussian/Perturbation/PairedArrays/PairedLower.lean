/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.CrossEntries
public import ELU.Probability.Gaussian.Chaos.StandardCoupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral control of a cross matrix between identity margins
-/

@[expose] public section
open Matrix Finset
open scoped Matrix
namespace ELU

variable {I J : Type*} [Fintype I] [Fintype J] {R : Matrix I J ℝ} {r : ℝ}

theorem EuclideanBound.cross_quadratic (h : EuclideanBound R r) (hr : 0 ≤ r)
    (x : I → ℝ) (y : J → ℝ) :
    |2 * (x ⬝ᵥ (R *ᵥ y))| ≤ r * ((∑ i, x i ^ 2) + ∑ j, y j ^ 2) := by
  have he := h.dot_sq x y
  rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have ht := sq_nonneg (r * ((∑ i, x i ^ 2) - ∑ j, y j ^ 2))
  linarith only [he,ht]

variable [DecidableEq I] [DecidableEq J]

theorem paired_identity_lower (h : EuclideanBound R r) (hr : 0 ≤ r) :
    SpectralLower (pairedCov 1 1 R) (1 - r) := by
  refine ⟨pairedCov_hermitian isHermitian_one isHermitian_one _, fun x ↦ ?_⟩
  let u : I → ℝ := fun i ↦ x (.inl i)
  let v : J → ℝ := fun j ↦ x (.inr j)
  have he : x = Sum.elim u v := by funext k; cases k <;> rfl
  have ht := (abs_le.mp (h.cross_quadratic hr u v)).1
  rw [← real_quadratic_apply, he, Fintype.sum_sum_type]
  simp only [star_trivial, pairedCov, coupling_quadratic, Sum.elim_inl, Sum.elim_inr]
  simp only [dotProduct, ← sq] at ht ⊢
  linarith only [ht]

theorem paired_single_lower (i : I) (j : J) (x : ℝ) :
    SpectralLower (pairedCov 1 1 (Matrix.single i j x)) (1 - |x|) :=
  paired_identity_lower (single_euclideanBound i j x) (abs_nonneg x)

theorem spectralLower_identity (I : Type*) [Fintype I] [DecidableEq I] :
    SpectralLower (1 : Matrix I I ℝ) 1 := by
  refine ⟨isHermitian_one, fun x ↦ ?_⟩
  rw [← real_quadratic_apply, one_mulVec]
  simp only [star_trivial, dotProduct, one_mul, sq, le_refl]

end ELU
