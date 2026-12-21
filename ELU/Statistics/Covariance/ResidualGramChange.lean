/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Covariance.RegressionBound
import Mathlib.Tactic.Linarith

/-!
# Deterministic perturbation of an inner product by block regression
-/

@[expose] public section
open Matrix Finset
open scoped Matrix
namespace ELU

variable {I J : Type*} [Fintype I] [Fintype J] {r D : ℝ}

theorem abs_dotProduct_of_sq_le {x y : I → ℝ} (hx : ∑ i, x i ^ 2 ≤ D)
    (hy : ∑ i, y i ^ 2 ≤ D) : |x ⬝ᵥ y| ≤ D := by
  have hn := sum_nonneg (s := univ) (fun i _ ↦ sq_nonneg (y i))
  have hp := hn.trans hy
  have hs : (x ⬝ᵥ y) ^ 2 ≤ D * D :=
    (sum_mul_sq_le_sq_mul_sq _ x y).trans (mul_le_mul hx hy hn hp)
  exact le_of_sq_le_sq (by rw [sq_abs, sq D]; exact hs) hp

/-- Control of four vectors in the lower dimensional space suffices. -/
theorem EuclideanBound.residual_gram_change {P : Matrix I J ℝ} (hp : EuclideanBound P r)
    {x y : I → ℝ} {u v : J → ℝ}
    (hx : ∑ j, (Pᵀ *ᵥ x) j ^ 2 ≤ D) (hy : ∑ j, (Pᵀ *ᵥ y) j ^ 2 ≤ D)
    (hu : ∑ j, u j ^ 2 ≤ D) (hv : ∑ j, v j ^ 2 ≤ D) :
    |(x - P *ᵥ u) ⬝ᵥ (y - P *ᵥ v) - x ⬝ᵥ y| ≤ (r ^ 2 + 2) * D := by
  have h1 := abs_dotProduct_of_sq_le hx hv
  have h2 := abs_dotProduct_of_sq_le hy hu
  have h3 := abs_dotProduct_of_sq_le
    ((hp u).trans (mul_le_mul_of_nonneg_left hu (sq_nonneg r)))
    ((hp v).trans (mul_le_mul_of_nonneg_left hv (sq_nonneg r)))
  rw [mulVec_transpose, ← dotProduct_mulVec] at h1 h2
  rw [dotProduct_comm y] at h2
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

/-- A componentwise bound at the selected coordinates and along the
regression coefficient vectors controls the full inner product. -/
theorem residualMap_gram_change [DecidableEq I] [DecidableEq J]
    {A : Matrix I I ℝ} {e : J ↪ I} (hp : EuclideanBound (blockPredictor A e) r)
    {x y : I → ℝ} (hx : ∀ j, ((blockPredictor A e)ᵀ *ᵥ x) j ^ 2 ≤ D)
    (hy : ∀ j, ((blockPredictor A e)ᵀ *ᵥ y) j ^ 2 ≤ D)
    (hu : ∀ j, x (e j) ^ 2 ≤ D) (hv : ∀ j, y (e j) ^ 2 ≤ D) :
    |(residualMap A e *ᵥ x) ⬝ᵥ (residualMap A e *ᵥ y) - x ⬝ᵥ y| ≤
      (r ^ 2 + 2) * (Fintype.card J * D) := by
  have hb (z : J → ℝ) (hz : ∀ j, z j ^ 2 ≤ D) : (∑ j, z j ^ 2) ≤ Fintype.card J * D := by
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun j _ ↦ hz j))
  simp only [residualMap, sub_mulVec, one_mulVec, ← mulVec_mulVec, rowSelection_apply]
  exact hp.residual_gram_change (hb _ hx) (hb _ hy) (hb _ hu) (hb _ hv)

end ELU
