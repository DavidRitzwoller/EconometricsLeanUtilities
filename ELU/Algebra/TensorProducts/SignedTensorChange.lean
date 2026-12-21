/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.TensorProducts.SignedWordChange
public import ELU.Algebra.TensorProducts.TensorDifference

/-!
# Summing the even-degree comparison in the tensor Hilbert space
-/

@[expose] public section
open Matrix Finset
namespace ELU

variable {I J H K : Type*} [Fintype I] [Fintype J] [Fintype H] [Fintype K] [DecidableEq K]
  {U V : K → Matrix I J ℝ} {S T : H → Matrix I J ℝ} {σ : H → K → ℝ}
  {b c : K → ℝ} {r e : ℝ}

theorem SignedComponents.tensor (h : SignedComponents σ S T U V r e b c)
    (hS : ∀ i, EuclideanBound (S i) 1) (hT : ∀ i, EuclideanBound (T i) 1)
    (hU : ∀ k, EuclideanBound (U k) 1) (hV : ∀ k, EuclideanBound (V k) 1)
    {x : TensorSeries J} (hx : ∀ m < 2, x m = 0) (ho : ∀ m, Odd m → x m = 0) :
    ‖∑ i, (tensorTransfer (S i) (hS i) x - tensorTransfer (T i) (hT i) x -
      ∑ k, (tensorTransfer (U k) (hU k) x - tensorTransfer (V k) (hV k) x))‖ ≤
      signedChangeCost H r e b c * ‖x‖ := by
  apply hilbert_norm_le h.nonneg
  intro m
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply, tensorTransfer_apply]
  by_cases hm : m < 2
  · simp [hx _ hm]
  by_cases hn : Odd m
  · simp [ho _ hn]
  have hh := (h.words (le_of_not_gt hm) (Nat.not_odd_iff_even.mp hn)).norm_le h.nonneg (x m)
  simp only [coordinateOperator_sum, coordinateOperator_sub] at hh
  exact hh

end ELU
