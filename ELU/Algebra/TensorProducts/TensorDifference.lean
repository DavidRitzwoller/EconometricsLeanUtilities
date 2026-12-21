/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.TensorProducts.WordInteraction
public import ELU.Algebra.TensorProducts.TensorTransfer
import Mathlib.Tactic.Positivity

/-!
# Finite changes of the tensor transfer on degrees two and above

Lower degrees are removed by the input, without assumptions on the
other argument in a bilinear pairing.
-/

@[expose] public section
open Matrix Finset
open scoped RealInnerProductSpace
namespace ELU

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  {S T : Matrix I J ℝ} {U : K → Matrix I J ℝ} {x : TensorSeries J} {r b e : ℝ}

theorem tensorTransfer_change (h : EuclideanBound S 1) (h' : EuclideanBound T 1)
    (hr : 0 ≤ r) (hr' : r < 1) (hs : EuclideanBound S r) (ht : EuclideanBound T r)
    (hb : 0 ≤ b) (hs' : EuclideanBound S b) (ht' : EuclideanBound T b)
    (he : 0 ≤ e) (hc : EuclideanBound (S - T) e) (hx : ∀ m < 2, x m = 0) :
    ‖tensorTransfer S h x - tensorTransfer T h' x‖ ≤ 2 / (1 - r) * b * e * ‖x‖ := by
  have hp := sub_pos.mpr hr'
  apply hilbert_norm_le (by positivity)
  intro m
  rw [FunLike.coe_sub, Pi.sub_apply, tensorTransfer_apply, tensorTransfer_apply]
  by_cases hm : m < 2
  · simp [hx _ hm]
  have hh := (wordPower_uniform_change hr hr' hs ht hb hs' ht' he hc (le_of_not_gt hm)).norm_le
    (by positivity) (x m)
  rw [coordinateOperator_sub] at hh
  exact hh

theorem tensorTransfer_interaction (h : EuclideanBound S 1)
    (h' : ∀ k, EuclideanBound (U k) 1) (hr : 0 ≤ r) (hr' : r < 1)
    (hs : EuclideanBound S r) (hu : S = ∑ k, U k) (ht : ∀ k, EuclideanBound (U k) r)
    {u v : K → ℝ} (hb : ∀ k, 0 ≤ u k) (hd : ∀ k, EuclideanBound (U k) (u k))
    (hc : ∀ k, 0 ≤ v k) (he : ∀ k, EuclideanBound (S - U k) (v k))
    (hx : ∀ m < 2, x m = 0) :
    ‖tensorTransfer S h x - ∑ k, tensorTransfer (U k) (h' k) x‖ ≤
      (1 / (1 - r) * ∑ k, u k * v k) * ‖x‖ := by
  have hp := sub_pos.mpr hr'
  have hbc : 0 ≤ ∑ k, u k * v k := sum_nonneg fun k _ ↦ mul_nonneg (hb k) (hc k)
  apply hilbert_norm_le (by positivity)
  intro m
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply, tensorTransfer_apply]
  by_cases hm : m < 2
  · simp [hx _ hm]
  have hh := (wordPower_uniform_interaction hr hr' hs hu ht hb hd hc he (le_of_not_gt hm)).norm_le
    (by positivity) (x m)
  rw [coordinateOperator_sub, coordinateOperator_sum] at hh
  exact hh

end ELU
