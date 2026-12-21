/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# Euclidean operator bounds in finite coordinates
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  {A : Matrix I J ℝ} {B : Matrix J K ℝ} {r s : ℝ}

/-- A coordinate form of a Euclidean operator norm bound. -/
def EuclideanBound (A : Matrix I J ℝ) (r : ℝ) : Prop :=
  ∀ x : J → ℝ, (∑ i, (A *ᵥ x) i ^ 2) ≤ r ^ 2 * ∑ j, x j ^ 2

theorem EuclideanBound.mono (ha : EuclideanBound A r) (hr : 0 ≤ r) (h : r ≤ s) :
    EuclideanBound A s := by
  intro x
  exact (ha x).trans (mul_le_mul_of_nonneg_right (by gcongr)
    (sum_nonneg fun _ _ ↦ sq_nonneg _))

theorem EuclideanBound.mul (ha : EuclideanBound A r) (hb : EuclideanBound B s) :
    EuclideanBound (A * B) (r * s) := by
  intro x
  rw [← mulVec_mulVec, mul_pow, mul_assoc]
  exact (ha _).trans (mul_le_mul_of_nonneg_left (hb _) (sq_nonneg _))

theorem euclideanBound_of_sum_sq (h : ∑ i, ∑ j, A i j ^ 2 ≤ r ^ 2) :
    EuclideanBound A r := by
  intro x
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (show 0 ≤ ∑ j, x j ^ 2 from
    sum_nonneg fun _ _ ↦ sq_nonneg _))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ sum_mul_sq_le_sq_mul_sq _ (A i) x

theorem EuclideanBound.dot_sq (ha : EuclideanBound A r) (u : I → ℝ) (v : J → ℝ) :
    (u ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ (∑ i, u i ^ 2) * (r ^ 2 * ∑ j, v j ^ 2) :=
  (sum_mul_sq_le_sq_mul_sq _ u _).trans (mul_le_mul_of_nonneg_left (ha _)
    (sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Rectangular matrix as a continuous operator in ℓ² coordinates. -/
noncomputable def coordinateOperator (A : Matrix I J ℝ) :
    EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ I := by
  classical
  exact (Matrix.toEuclideanLin A).toContinuousLinearMap

theorem coordinateOperator_apply (x : EuclideanSpace ℝ J) :
    (coordinateOperator A x).ofLp = A *ᵥ x.ofLp := rfl

theorem EuclideanBound.norm_le (ha : EuclideanBound A r) (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ J) : ‖coordinateOperator A x‖ ≤ r * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, coordinateOperator_apply]
  simp only [Real.norm_eq_abs, sq_abs]
  exact ha _

theorem EuclideanBound.transpose (ha : EuclideanBound A r) :
    EuclideanBound Aᵀ r := by
  intro x
  have h := ha.dot_sq x (Aᵀ *ᵥ x)
  rw [← dotProduct_transpose_mulVec] at h
  simp only [dotProduct, ← sq] at h
  have hn : 0 ≤ ∑ j, (Aᵀ *ᵥ x) j ^ 2 := sum_nonneg fun j _ ↦ sq_nonneg _
  rcases hn.eq_or_lt with he | hp
  · rw [← he]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ ↦ sq_nonneg _)
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [← sq, mul_comm (r ^ 2), mul_assoc]
  exact h

end ELU
