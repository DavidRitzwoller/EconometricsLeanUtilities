/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.GramCongruence
import Mathlib.Tactic.Ring

/-!
# Mean squared Frobenius error of a projected Gaussian Gram matrix
-/

@[expose] public section
open Matrix MeasureTheory ProbabilityTheory Finset
namespace ELU

variable {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
  {μ : Measure Ω} {X : Ω → J → I → ℝ} {A : Matrix I I ℝ} {B : Matrix J J ℝ}
  {P D : Matrix I I ℝ} {R r : ℝ}

/-- Squared Frobenius distance on the unnormalized Gram scale. -/
noncomputable def gramProjectionError (P : Matrix I I ℝ) (z : J → I → ℝ) :=
  ∑ i, ∑ k, (rowGram (mixRows P z) i k - rowGram z i k) ^ 2

theorem gramProjectionError_nonneg (P : Matrix I I ℝ) (z : J → I → ℝ) :
    0 ≤ gramProjectionError P z :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem GaussianArray.integrable_gramProjectionError (h : GaussianArray μ X A B)
    (P : Matrix I I ℝ) : Integrable (fun ω ↦ gramProjectionError P (X ω)) μ := by
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ ?_
  exact (((h.rows P).rowGram_memLp i k).sub (h.rowGram_memLp i k)).integrable_sq

theorem GaussianArray.integrable_rowGram_row_sq (h : GaussianArray μ X A B)
    (D : Matrix I I ℝ) (i : I) :
    Integrable (fun ω ↦ ∑ k, (D * Matrix.of (rowGram (X ω))) i k ^ 2) μ := by
  refine integrable_finsetSum _ fun k _ ↦ ?_
  have hm : MemLp (fun ω ↦ ∑ j, D i j * rowGram (X ω) j k) 2 μ :=
    memLp_finsetSum _ fun j _ ↦ (h.rowGram_memLp j k).const_mul _
  exact hm.integrable_sq

/-- Use the row covariance operator bound once for the trace term and
twice for the squared covariance term. -/
theorem GaussianArray.integral_rowGram_sq_le (h : GaussianArray μ X A B)
    (ha : EuclideanBound A R) (hr : 0 ≤ R) (ht : 0 ≤ A.trace)
    (hd : (∑ i, ∑ j, D i j ^ 2) ≤ r) :
    (∫ ω, ∑ i, ∑ k, (D * Matrix.of (rowGram (X ω))) i k ^ 2 ∂μ) ≤
      ((∑ a, ∑ b, B a b ^ 2) * A.trace * R +
      (B.trace ^ 2 + ∑ a, ∑ b, B a b ^ 2) * R ^ 2) * r := by
  rw [integral_finsetSum _ (fun i _ ↦ h.integrable_rowGram_row_sq D i)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [h.integral_rowGram_row_sq, add_mul _ _ (∑ j, D i j ^ 2), mul_assoc _ R,
    mul_assoc _ (R ^ 2), sq R]
  exact add_le_add (mul_le_mul_of_nonneg_left (ha.congruence_row hr D i) (by positivity))
    (mul_le_mul_of_nonneg_left ((ha.mul ha).congruence_row (mul_nonneg hr hr) D i)
      (by positivity))

/-- A projection removing at most r orthogonal directions has this
mean squared error, and the hypotheses also allow other contractions. -/
theorem GaussianArray.integral_gramProjectionError_le [DecidableEq I]
    (h : GaussianArray μ X A B) (ha : EuclideanBound A R) (hr : 0 ≤ R) (ht : 0 ≤ A.trace)
    (hc : EuclideanBound (1 - P) 1) (hd : (∑ i, ∑ j, ((1 : Matrix I I ℝ) - P) i j ^ 2) ≤ r) :
    (∫ ω, gramProjectionError P (X ω) ∂μ) ≤
      9 * (((∑ a, ∑ b, B a b ^ 2) * A.trace * R +
      (B.trace ^ 2 + ∑ a, ∑ b, B a b ^ 2) * R ^ 2) * r) := by
  have hi := integrable_finsetSum univ fun i _ ↦ h.integrable_rowGram_row_sq (1 - P) i
  have he (ω : Ω) : gramProjectionError P (X ω) ≤
      9 * ∑ i, ∑ k, ((1 - P : Matrix I I ℝ) * Matrix.of (rowGram (X ω))) i k ^ 2 := by
    have hs := sum_sq_congruence_sub (rowGram_transpose (X ω)) hc
    rw [sub_sub_cancel, ← rowGram_congruence] at hs
    exact hs
  refine (integral_mono (h.integrable_gramProjectionError P) (hi.const_mul 9) he).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h.integral_rowGram_sq_le ha hr ht hd) (by norm_num)

end ELU
