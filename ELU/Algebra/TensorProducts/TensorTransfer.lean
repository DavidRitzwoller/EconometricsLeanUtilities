/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.TensorProducts.WordOperator
public import ELU.Algebra.TensorProducts.HilbertBlocks

/-!
# Tensor powers on the Hilbert direct sum
-/

@[expose] public section
open Matrix
open scoped RealInnerProductSpace
namespace ELU

variable {I J : Type*} [Fintype I] [Fintype J] {S : Matrix I J ℝ} {r : ℝ}

/-- The degree-m operator, on all words. -/
noncomputable def tensorPowerMap (S : Matrix I J ℝ) (m : ℕ) :
    WordSpace J m →L[ℝ] WordSpace I m :=
  coordinateOperator (wordMatrix fun _ : Fin m ↦ S)

theorem tensorPowerMap_le (h : EuclideanBound S r) (hr : 0 ≤ r) (m : ℕ)
    (x : WordSpace J m) : ‖tensorPowerMap S m x‖ ≤ r ^ m * ‖x‖ :=
  tensorPower_bound h hr _ _

/-- Direct sum of the tensor powers of a contraction. -/
noncomputable def tensorTransfer (S : Matrix I J ℝ) (h : EuclideanBound S 1) :
    TensorSeries J →L[ℝ] TensorSeries I :=
  hilbertBlocks (tensorPowerMap S) zero_le_one fun m x ↦ by
    simpa only [one_pow] using tensorPowerMap_le h zero_le_one m x

theorem tensorTransfer_apply (h : EuclideanBound S 1) (x : TensorSeries J) (m : ℕ) :
    tensorTransfer S h x m = tensorPowerMap S m (x m) := rfl

theorem tensorTransfer_exp (h : EuclideanBound S 1) (t : J → ℝ) :
    tensorTransfer S h (exponentialTensor t) = exponentialTensor (S *ᵥ t) := by
  apply lp.ext
  funext m
  exact wordMatrix_purePower S t m

/-- Removing the first k degrees improves the contraction to the kth power. -/
theorem tensorTransfer_norm_le (h : EuclideanBound S 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hb : EuclideanBound S r) {k : ℕ} {x : TensorSeries J}
    (hx : ∀ m < k, x m = 0) :
    ‖tensorTransfer S h x‖ ≤ r ^ k * ‖x‖ := by
  apply hilbert_norm_le (pow_nonneg hr _)
  intro m
  rw [tensorTransfer_apply]
  by_cases hm : m < k
  · simp [hx _ hm]
  exact (tensorPowerMap_le hb hr m (x m)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr' (le_of_not_gt hm)) (norm_nonneg _))

end ELU
