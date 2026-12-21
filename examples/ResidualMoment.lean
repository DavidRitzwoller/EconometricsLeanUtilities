import ELU.Probability.Gaussian.Moments.ResidualMoment
import ELU.Probability.Gaussian.Moments.GaussianProductNorm
import ELU.Algebra.Projections.CenteringSupport
import Mathlib.Tactic.NormNum

open ELU Matrix MeasureTheory ProbabilityTheory Real Finset
open scoped Matrix

-- The Gaussian product bound allows a repeated coordinate.
example : lpNorm (fun x : Fin 2 → ℝ ↦ x 0 * x 0) 2
    (Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)) ≤ √3 := by
  simpa using (gaussianVector_pi (Fin 2)).product_norm (K := 1) (by simp) 0 0

-- In dimension five, centering leaves four degrees of freedom.
example :
    lpNorm (fun z ↦ residualChange (centeringMatrix 5) (centeringMatrix 5 *ᵥ z) 0 1) 2
      (Measure.pi (fun _ : Fin 5 ↦ gaussianReal 0 1)) ≤ 3 := by
  let H := centeringMatrix 5
  have hs : Hᵀ = H := centering_transpose _
  have hp : H * H = H := centering_mul_self _
  have h := (gaussianVector_pi (Fin 5)).mulVec H
  rw [mul_one, hs, hp] at h
  have ha : H.PosSemidef := by
    have hh := centering_posSemidef (n := 5) 1 Matrix.PosSemidef.one
    simpa only [mul_one, centering_transpose, centering_mul_self] using hh
  have he (i) : ha.1.eigenvalues i ≤ 1 := by
    have hh := centering_eigenvalue_le (n := 5) 1 Matrix.PosSemidef.one zero_le_one
      (by intro k; simp [Matrix.one_apply, apply_ite abs]) i
    simpa only [mul_one, centering_transpose, centering_mul_self] using hh
  have hQ (z) : |z ⬝ᵥ (H *ᵥ z)| ≤ 1 * (∑ l, z l ^ 2) := by
    have hu := symmetric_mulVec_sq hs z
    rw [hp] at hu
    rw [← hu, abs_of_nonneg (sum_nonneg fun _ _ ↦ mul_self_nonneg _), one_mul]
    simpa only [H, centering_mulVec, dotProduct, sq] using sum_sq_center_le z
  have ht : (∑ i, H i i) = 4 := by
    rw [centering_trace_of_pos (by decide : 0 < 5)]
    norm_num
  have hz (i) : ∑ j, H i j = 0 := by
    norm_num [H, centeringMatrix, centerWeight, sum_sub_distrib]
  have hl (z) : 1 * ((H *ᵥ z) ⬝ᵥ (H *ᵥ z)) ≤ z ⬝ᵥ (H *ᵥ z) := by
    rw [one_mul, symmetric_mulVec_sq (centering_transpose 5) z, centering_mul_self]
  have hd (i) : H i i ≤ 1 := by norm_num [H, centeringMatrix, centerWeight]
  have hb := (h.residual_moment ha hz (centering_transpose 5) (centering_mul_self 5)
    (by rw [ht]; norm_num) (centering_mul_self 5) one_pos hl zero_le_one he hQ hd
    0 1 (q := 1) one_pos).2
  rw [ht] at hb
  norm_num at hb
  exact hb
