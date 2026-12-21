/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Regression.BlockRegression

/-!
# Euclidean bounds for the block regression matrix
-/

@[expose] public section
open Matrix Real Finset
open scoped Matrix
namespace ELU

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix I I ℝ} {c C : ℝ}

omit [DecidableEq I] in
/-- A quadratic upper bound on a covariance also bounds its action. -/
theorem euclideanBound_of_psd_upper (ha : A.PosSemidef) (hc : 0 ≤ C)
    (hu : ∀ x : I → ℝ, (∑ i, ∑ j, x i * A i j * x j) ≤ C * ∑ i, x i ^ 2) :
    EuclideanBound A C := by
  classical
  obtain ⟨R,_,hr,he,_⟩ := exists_projected_sqrt ha (Matrix.mul_one A)
  have hb : EuclideanBound R (√C) := by
    intro x
    have hi := hu x
    rw [← real_quadratic_apply, star_trivial, ← he, ← symmetric_mulVec_sq hr] at hi
    rw [Real.sq_sqrt hc]
    simpa only [dotProduct, sq] using hi
  simpa only [he, Real.mul_self_sqrt hc] using hb.mul hb

omit [DecidableEq J] in
theorem rowSelection_bound (e : J ↪ I) : EuclideanBound (rowSelection e) 1 := by
  intro x
  rw [rowSelection_apply, one_pow, one_mul]
  have he := sum_le_sum_of_subset_of_nonneg (f := fun i ↦ x i ^ 2)
    (subset_univ (univ.map e)) (fun _ _ _ ↦ sq_nonneg _)
  rw [Finset.sum_map] at he
  exact he

omit [DecidableEq I] in
/-- A principal block inherits the same inverse bound. -/
theorem principal_inverse_bound (ha : A.PosDef) (hc : 0 < c) (e : J ↪ I)
    (hl : ∀ x : I → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * A i j * x j) :
    EuclideanBound (A.submatrix e e)⁻¹ c⁻¹ := by
  obtain ⟨R,W,_,hw,he,_,hwr,hb⟩ := covariance_root_pair (ha.submatrix e.injective)
    (principal_quadratic_lower ha.isHermitian hl e.injective)
  have hW : EuclideanBound W (√c)⁻¹ := by
    intro x
    rw [inv_pow, Real.sq_sqrt hc.le, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hb x
  have hi : (A.submatrix e e)⁻¹ = W * W := by
    apply Matrix.inv_eq_left_inv
    rw [← he, ← Matrix.mul_assoc, Matrix.mul_assoc W W, hwr, Matrix.mul_one, hwr]
  rw [hi]
  simpa only [← mul_inv, Real.mul_self_sqrt hc.le] using hW.mul hW

/-- Uniform in the size of the selected block. -/
theorem blockPredictor_bound (ha : A.PosDef) (hc : 0 < c) (hC : 0 ≤ C) (e : J ↪ I)
    (hl : ∀ x : I → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * A i j * x j)
    (hu : ∀ x : I → ℝ, (∑ i, ∑ j, x i * A i j * x j) ≤ C * ∑ i, x i ^ 2) :
    EuclideanBound (blockPredictor A e) (C / c) := by
  have hb := (euclideanBound_of_psd_upper ha.posSemidef hC hu).mul (rowSelection_bound e).transpose
  simpa only [blockPredictor, mul_one, div_eq_mul_inv] using
    hb.mul (principal_inverse_bound ha hc e hl)

omit [DecidableEq I] [DecidableEq J] in
theorem EuclideanBound.column_sq {P : Matrix I J ℝ} {r : ℝ} (hp : EuclideanBound P r)
    (j : J) : (∑ i, P i j ^ 2) ≤ r ^ 2 := by
  classical
  have he := hp (Pi.single j 1)
  rw [Matrix.mulVec_single_one] at he
  simpa [Pi.single_apply] using he

omit [DecidableEq I] [DecidableEq J] in
theorem EuclideanBound.congruence_diagonal {P : Matrix I J ℝ} {r : ℝ}
    (hp : EuclideanBound P r) (hC : 0 ≤ C)
    (hu : ∀ x : I → ℝ, (∑ i, ∑ l, x i * A i l * x l) ≤ C * ∑ i, x i ^ 2)
    (j : J) : (Pᵀ * A * P) j j ≤ C * r ^ 2 := by
  have he := (hu (fun i ↦ P i j)).trans
    (mul_le_mul_of_nonneg_left (hp.column_sq j) hC)
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  rw [sum_comm]
  exact he

end ELU
