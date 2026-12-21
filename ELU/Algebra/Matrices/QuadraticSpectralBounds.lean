/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.QuadraticForms.QuadraticBlock
public import ELU.Statistics.Covariance.RegressionBound
import Mathlib.Tactic.Ring

/-!
# Upper and lower spectral estimates for Gaussian quadratic variances
-/

@[expose] public section
open Matrix Finset
open scoped Matrix
namespace ELU

variable {I : Type*} [Fintype I] {A M : Matrix I I ℝ} {c C : ℝ}

/-- Move a linear transformation of the observations to the coefficients. -/
theorem quadraticVariance_congruence (A M P : Matrix I I ℝ) :
    quadraticVariance A (P * M * Pᵀ) = quadraticVariance (Pᵀ * A * P) M := by
  unfold quadraticVariance
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ Pᵀ]
  simp only [Matrix.mul_assoc]

theorem quadraticVariance_upper (A : Matrix I I ℝ) (hm : EuclideanBound M C) :
    quadraticVariance A M ≤ 2 * C ^ 2 * ∑ i, ∑ j, A i j ^ 2 := by
  rw [quadraticVariance, Matrix.mul_assoc (A * M) A M, mul_assoc (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ((trace_square_le _).trans ?_) (by norm_num)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have he := hm.transpose (A i)
  rw [mulVec_transpose] at he
  exact he

theorem quadraticVariance_lower (ha : A.IsHermitian) (hm : M.PosDef)
    (hc : 0 < c) (hl : ∀ x : I → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * M i j * x j) :
    2 * c ^ 2 * (∑ i, ∑ j, A i j ^ 2) ≤ quadraticVariance A M := by
  classical
  obtain ⟨R,S,hr,hs,he,hrs,hsr,hb⟩ := covariance_root_pair hm hl
  have ht := sum_sq_congruence_scaled hc.le hb (R * A * R)
  rw [hs, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hsr, Matrix.one_mul, Matrix.mul_assoc,
    hrs, Matrix.mul_one] at ht
  have hu : (R * A * R).IsHermitian := by
    have hR : R.IsHermitian := by simpa [IsHermitian] using hr
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hR.eq, ha.eq, Matrix.mul_assoc]
  have hv : quadraticVariance A M = 2 * (∑ i, ∑ j, (R * A * R) i j ^ 2) := by
    rw [show M = R * 1 * Rᵀ by rw [Matrix.mul_one, hr, he], quadraticVariance_congruence,
      hr, quadraticVariance, Matrix.mul_one, Matrix.mul_one,
      trace_pair (R * A * R) (R * A * R) (fun i j ↦ hu.apply j i)]
    simp only [sq]
  rw [hv, mul_assoc (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)

end ELU
