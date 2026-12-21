/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.TensorProducts.MatrixContraction
public import ELU.Probability.Gaussian.Likelihood.RelativeCovariance
public import ELU.Probability.Gaussian.Comparison.PrincipalPerturbation
import Mathlib.Tactic.FieldSimp

/-!
# Whitening two principal blocks with a common lower bound
-/

@[expose] public section
open Matrix Finset Real
open scoped Matrix
namespace ELU

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
  {A : Matrix I I ℝ} {c : ℝ}

noncomputable def rowSelection (f : J → I) : Matrix J I ℝ :=
  (1 : Matrix I I ℝ).submatrix f id

omit [Fintype J] in
theorem rowSelection_apply (f : J → I) (x : I → ℝ) :
    rowSelection f *ᵥ x = x ∘ f := by
  ext j
  exact congrFun (one_mulVec x) (f j)

omit [Fintype J] [Fintype K] in
theorem rowSelection_mul (f : J → I) (g : K → I) :
    rowSelection f * A * (rowSelection g)ᵀ = A.submatrix f g := by
  ext j k
  simp [rowSelection, Matrix.mul_apply, Matrix.one_apply]

omit [DecidableEq I] in
/-- A covariance factor and the inverse acting on selected coordinates. -/
theorem block_whitening [DecidableEq J] (ha : A.PosDef) (hc : 0 < c)
    (hl : ∀ x : I → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * A i j * x j)
    {f : J → I} (hf : Function.Injective f) :
    ∃ R W : Matrix J J ℝ, R * W = 1 ∧ W * A.submatrix f f * Wᵀ = 1 ∧
      EuclideanBound W (√c)⁻¹ := by
  obtain ⟨R,W,_,hw,he,hrw,hwr,hb⟩ := covariance_root_pair (ha.submatrix hf)
    (principal_quadratic_lower ha.isHermitian hl hf)
  refine ⟨R,W,hrw,?_,?_⟩
  · rw [← he, ← Matrix.mul_assoc, hwr, Matrix.one_mul, hw, hrw]
  · intro x
    rw [inv_pow, Real.sq_sqrt hc.le, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hb x

/-- The blocks may overlap. The squared norm of the standardized cross
block is bounded by the cross sum of squares divided by c squared. -/
theorem whitened_cross_bound {f : J → I} {g : K → I} {W : Matrix J J ℝ}
    {Z : Matrix K K ℝ} (hc : 0 < c)
    (hw : EuclideanBound W (√c)⁻¹) (hz : EuclideanBound Z (√c)⁻¹) :
    EuclideanBound ((W * rowSelection f) * A * (Z * rowSelection g)ᵀ)
      (√(∑ j, ∑ k, A (f j) (g k) ^ 2) / c) := by
  have hn : 0 ≤ ∑ j, ∑ k, A (f j) (g k) ^ 2 :=
    sum_nonneg fun j _ ↦ sum_nonneg fun k _ ↦ sq_nonneg _
  have ha : EuclideanBound (A.submatrix f g) (√(∑ j, ∑ k, A (f j) (g k) ^ 2)) := by
    apply euclideanBound_of_sum_sq
    rw [Real.sq_sqrt hn]
    exact le_rfl
  rw [transpose_mul, Matrix.mul_assoc W, ← Matrix.mul_assoc _ _ Zᵀ,
    Matrix.mul_assoc W, rowSelection_mul]
  have hb := (hw.mul ha).mul hz.transpose
  rwa [mul_comm (√c)⁻¹, mul_assoc, ← mul_inv, Real.mul_self_sqrt hc.le, ← div_eq_mul_inv] at hb

end ELU
