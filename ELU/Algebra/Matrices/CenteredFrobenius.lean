/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Algebra.Projections.CenteredQuadratic
public import ELU.Algebra.Projections.CenteredCovariance
public import ELU.Statistics.Decision.WeightedRMS
public import ELU.Algebra.Matrices.QuadraticSpectralBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Frobenius mass retained by double centering
-/

@[expose] public section
open Matrix Finset
open scoped Matrix
namespace ELU
variable {n : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}

theorem sum_sq_center_eq (hn : 0 < n) (x : Fin n → ℝ) :
    (∑ i, center x i ^ 2) = (∑ i, x i ^ 2) - (∑ i, x i) ^ 2 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he := sampleMean_sq_sub hn x 0
  simp only [sub_zero, zero_sub, neg_sq, sampleMean] at he
  field_simp at he ⊢
  linarith only [he]

theorem right_centered_sq (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i, ∑ j, (A * (centeringMatrix n)ᵀ) i j ^ 2) =
      (∑ i, ∑ j, A i j ^ 2) - (∑ i, (∑ j, A i j) ^ 2) / n := by
  rw [sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [mul_centering_apply]
  exact sum_sq_center_eq hn (A i)

/-- At most twice the sum of the squared row totals divided by n is lost. -/
theorem double_centered_lower (hn : 0 < n) (ha : A.IsHermitian) :
    (∑ i, ∑ j, A i j ^ 2) - 2 * (∑ i, (∑ j, A i j) ^ 2) / n ≤
      ∑ i, ∑ j, (centeringMatrix n * A * (centeringMatrix n)ᵀ) i j ^ 2 := by
  let P := centeringMatrix n
  have he : (∑ i, ∑ j, (P * A) i j ^ 2) = (∑ i, ∑ j, (A * Pᵀ) i j ^ 2) := by
    have hs : Aᵀ = A := by simpa [IsHermitian] using ha
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
      rw [← transpose_apply (P * A), transpose_mul, hs]
  have hr (i) : (∑ j, (P * A) i j) = center (fun k ↦ ∑ j, A k j) i := by
    simp only [P, centering_mul_apply, center, sampleMean, sum_sub_distrib, ← sum_div]
    rw [sum_comm (f := fun j k ↦ A k j)]
  have ht := sum_sq_center_le (fun k ↦ ∑ j, A k j)
  simp_rw [← hr] at ht
  rw [right_centered_sq hn, he, right_centered_sq hn]
  rw [mul_div_assoc (2 : ℝ)]
  unfold P at ht
  linarith only [div_le_div_of_nonneg_right ht (by positivity : 0 ≤ (n : ℝ))]

/-- A lower bound on the original covariance gives a nontrivial bound
for the variance after centering, even though centering destroys rank. -/
theorem centered_quadraticVariance_lower (hn : 0 < n) (ha : A.IsHermitian) (hm : M.PosDef)
    (hc : 0 < c) (hl : ∀ x : Fin n → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * M i j * x j) :
    2 * c ^ 2 * ((∑ i, ∑ j, A i j ^ 2) - 2 * (∑ i, (∑ j, A i j) ^ 2) / n) ≤
      quadraticVariance A (centeringMatrix n * M * (centeringMatrix n)ᵀ) := by
  rw [quadraticVariance_congruence, centering_transpose]
  have ht : (centeringMatrix n * A * centeringMatrix n).IsHermitian := by
    have hp : (centeringMatrix n).IsHermitian := by
      simpa [IsHermitian] using centering_transpose n
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hp.eq, ha.eq, Matrix.mul_assoc]
  have hu := double_centered_lower hn ha
  rw [centering_transpose] at hu
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * c ^ 2)).trans
    (quadraticVariance_lower ht hm hc hl)

end ELU
