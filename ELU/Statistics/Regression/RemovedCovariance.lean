/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Regression.ResidualLoad
public import ELU.Probability.Gaussian.GramMatrices.Tails.ProjectedGramTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local covariance change under residualization
-/

@[expose] public section
open Matrix Finset Real
namespace ELU

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {D r : ℝ}

theorem removedRows_diagonal (hD : 0 ≤ D)
    (hq : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ D * ∑ j, v j ^ 2) (x : Fin n → ℝ) (i : Fin n) :
    (removedRows x * A * (removedRows x)ᵀ) i i ≤ 2 * D * residualLoad A x i := by
  have he : (removedRows x * A * (removedRows x)ᵀ) i i =
      removedRows x i ⬝ᵥ (A *ᵥ removedRows x i) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  rw [he]
  refine (hq _).trans ((mul_le_mul_of_nonneg_left (removedRows_sq x i) hD).trans ?_)
  unfold residualLoad
  linarith [mul_nonneg hD (sq_nonneg ((A *ᵥ unitDirection x) i))]

/-- One coefficient controls the removed factor on the left, on
the right, and on both sides at once. -/
structure RemovalBound {I : Type*} [Fintype I] [DecidableEq I] (A P : Matrix I I ℝ)
    (i k : I) (r : ℝ) : Prop where
  left : |((1 - P) * A) i k| ≤ r
  right : |(A * ((1 : Matrix I I ℝ) - P)ᵀ) i k| ≤ r
  both : |(((1 : Matrix I I ℝ) - P) * A * ((1 : Matrix I I ℝ) - P)ᵀ) i k| ≤ r

theorem residual_removalBound (ha : A.PosSemidef)
    (hs : ∀ i, |∑ j, A i j| ≤ D) (hD : 1 ≤ D)
    (hq : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ D * ∑ j, v j ^ 2)
    (x : Fin n → ℝ) (i k : Fin n) (hr : D * (residualLoad A x i + residualLoad A x k) ≤ r) :
    RemovalBound A (Matrix.of (residualWeight x)) i k r := by
  have hd : 0 ≤ D := by linarith
  have hp : (removedRows x * A * (removedRows x)ᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact ha.mul_mul_conjTranspose_same _
  refine ⟨(removedRows_mixed ha.1 hs hD x i k).trans hr, ?_, ?_⟩
  · change |(A * (removedRows x)ᵀ) i k| ≤ r
    have he : A * (removedRows x)ᵀ = (removedRows x * A)ᵀ := by
      rw [transpose_mul, show Aᵀ = A by rw [← conjTranspose_eq_transpose_of_trivial]; exact ha.1]
    rw [he, transpose_apply]
    exact (removedRows_mixed ha.1 hs hD x k i).trans (by rwa [add_comm])
  · refine (covariance_abs_le_diagonal_avg hp i k).trans ?_
    linarith [removedRows_diagonal hd hq x i, removedRows_diagonal hd hq x k]

variable {I : Type*} [Fintype I] [DecidableEq I] {S P : Matrix I I ℝ} {i k : I}

theorem RemovalBound.mixed (h : RemovalBound S P i k r) :
    |(P * S * ((1 : Matrix I I ℝ) - P)ᵀ) i k| ≤ 2 * r := by
  have hb := h.both
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.sub_apply] at hb
  rw [abs_sub_comm] at hb
  have ht := abs_sub_le ((P * S * ((1 : Matrix I I ℝ) - P)ᵀ) i k)
    ((S * ((1 : Matrix I I ℝ) - P)ᵀ) i k) 0
  rw [sub_zero, sub_zero] at ht
  linarith [h.right]

theorem RemovalBound.fitted (h : RemovalBound S P i k r) :
    |(P * S * Pᵀ) i k - S i k| ≤ 3 * r := by
  have hm := h.mixed
  have hl := h.left
  rw [transpose_sub, transpose_one, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply] at hm
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply] at hl
  rw [abs_sub_comm]
  exact (abs_sub_le _ ((P * S) i k) _).trans (by linarith)

theorem RemovalBound.gramChange (h : RemovalBound S P i k r)
    (hi : RemovalBound S P i i r) (hk : RemovalBound S P k k r)
    (hii : S i i = 1) (hr : r ≤ 1) : GramChange S P i k r := by
  refine ⟨h.left.trans (by linarith [le_trans (abs_nonneg _) h.left]), h.mixed,
    (le_abs_self _).trans hi.both, (le_abs_self _).trans hk.both, ?_⟩
  linarith [(abs_le.mp hi.fitted).2]

end ELU
