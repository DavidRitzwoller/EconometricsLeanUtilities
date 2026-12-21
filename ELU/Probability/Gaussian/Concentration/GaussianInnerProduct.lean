/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianArrayLaw
public import ELU.Probability.Conditional.SelectedGaussianProducts
import ELU.Probability.Moments.AllMoments
import ELU.Probability.Gaussian.Moments.GaussianMoments
import Mathlib.Tactic.Ring

/-!
# Inner products of columns of a Gaussian array

The row covariance may be singular. The columns need not be
independent and the two column labels may coincide.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem GaussianVector.product_memLp_two [Finite I] {X : Ω → I → ℝ} {A : Matrix I I ℝ}
    (h : GaussianVector μ X A) (i j : I) :
    MemLp (fun ω ↦ X ω i * X ω j) 2 μ := by
  let := Fintype.ofFinite I
  exact ((allMoments_gaussian (h.joint.eval i)).mul
    (allMoments_gaussian (h.joint.eval j))) 2 (by simp)

theorem GaussianVector.product_covariance [Finite I] {X : Ω → I → ℝ} {A : Matrix I I ℝ}
    (h : GaussianVector μ X A) (i j k l : I) :
    cov[fun ω ↦ X ω i * X ω j, fun ω ↦ X ω k * X ω l; μ] =
      A i k * A j l + A i l * A j k := by
  let := Fintype.ofFinite I
  have := h.joint.isProbabilityMeasure
  rw [covariance_eq_sub (h.product_memLp_two i j) (h.product_memLp_two k l),
    h.product_mean, h.product_mean]
  have he := gaussian_fourth_mixed h.joint h.mean i j k l
  simp only [Pi.mul_apply, h.cov, mul_assoc] at he ⊢
  rw [he]
  ring

variable [Fintype I] [Finite J] {X : Ω → J → I → ℝ} {A : Matrix I I ℝ} {B : Matrix J J ℝ}

/-- The trace fixes the mean and the squared Frobenius norm fixes the
variance up to a factor involving just the two column labels. -/
theorem GaussianArray.innerProduct_moments (h : GaussianArray μ X A B) (j l : J) :
    MemLp (fun ω ↦ ∑ i, X ω j i * X ω l i) 2 μ ∧
    (∫ ω, ∑ i, X ω j i * X ω l i ∂μ) = (∑ i, A i i) * B j l ∧
    Var[fun ω ↦ ∑ i, X ω j i * X ω l i; μ] =
      (B j j * B l l + B j l * B l j) * ∑ i, ∑ k, A i k ^ 2 := by
  let := Fintype.ofFinite J
  have := h.joint.isProbabilityMeasure
  have hm (i : I) : MemLp (fun ω ↦ X ω j i * X ω l i) 2 μ :=
    h.vector.product_memLp_two (j,i) (l,i)
  refine ⟨memLp_finsetSum _ (fun i _ ↦ hm i), ?_, ?_⟩
  · rw [integral_finsetSum _ (fun i _ ↦ (hm i).integrable one_le_two), sum_mul]
    exact sum_congr rfl fun i _ ↦ h.vector.product_mean (j,i) (l,i)
  · rw [variance_fun_sum (X := fun i ω ↦ X ω j i * X ω l i) hm]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ ?_
    refine (h.vector.product_covariance (j,i) (l,i) (j,k) (l,k)).trans ?_
    simp only [Matrix.of_apply]
    ring

theorem GaussianArray.innerProduct_tail (h : GaussianArray μ X A B) (j l : J)
    {u : ℝ} (hu : 0 < u) (hj : B j j = 1) (hl : B l l = 1)
    (ha : |B j l| ≤ 1) (hb : |B l j| ≤ 1) :
    μ {ω | u ≤ |(∑ i, X ω j i * X ω l i) - (∑ i, A i i) * B j l|} ≤
      ENNReal.ofReal (2 * (∑ i, ∑ k, A i k ^ 2) / u ^ 2) := by
  let := Fintype.ofFinite J
  have := h.joint.isProbabilityMeasure
  obtain ⟨hm, he, hv⟩ := h.innerProduct_moments j l
  have ht := meas_ge_le_variance_div_sq hm hu
  rw [he, hv, hj, hl] at ht
  refine ht.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (by positivity)) (sq_nonneg _)))
  have h1 := (le_abs_self (B j l * B l j)).trans
    ((abs_mul _ _).le.trans (mul_le_mul ha hb (abs_nonneg _) zero_le_one))
  norm_num at h1 ⊢
  linarith

end ELU
