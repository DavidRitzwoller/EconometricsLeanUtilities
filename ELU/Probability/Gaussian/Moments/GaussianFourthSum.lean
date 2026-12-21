/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianVector
public import ELU.Probability.Gaussian.Moments.GaussianMoments
public import ELU.Algebra.FiniteSums.PairContractions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absolute sums of mixed Gaussian fourth moments
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
  {X : Ω → I → ℝ} {A : Matrix I I ℝ} {D e : ℝ}

/-- The three Wick pairings have a common absolute sum bound. -/
theorem GaussianVector.fourth_sum (h : GaussianVector μ X A)
    (hr : ∀ i, ∑ j, |A i j| ≤ D) :
    (∑ i, ∑ j, ∑ k, ∑ l,
      |∫ ω, (X ω i * X ω j) * (X ω k * X ω l) ∂μ|) ≤
      3 * (Fintype.card I : ℝ) ^ 2 * D ^ 2 := by
  have ht : (∑ i, ∑ j, |A i j|) ≤ (Fintype.card I : ℝ) * D := by
    simpa using sum_le_sum (s := univ) fun i _ ↦ hr i
  have hm : (∑ i, ∑ j, ∑ k, ∑ l, |A i j| * |A k l|) ≤
      (Fintype.card I : ℝ) ^ 2 * D ^ 2 := by
    simp_rw [← mul_sum, ← sum_mul, ← mul_pow, sq]
    exact mul_self_le_mul_self (by positivity) ht
  have hu (i j k l : I) : |∫ ω, (X ω i * X ω j) * (X ω k * X ω l) ∂μ| ≤
      |A i j| * |A k l| + |crossPair (fun a b ↦ A a b) i j k l| := by
    have he := gaussian_fourth_mixed h.joint h.mean i j k l
    simp only [h.cov, mul_assoc, add_assoc] at he
    simp only [mul_assoc, he, crossPair, ← abs_mul]
    exact abs_add_le _ _
  refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ sum_le_sum fun k _ ↦
    sum_le_sum fun l _ ↦ hu i j k l).trans ?_
  simp only [sum_add_distrib]
  linarith only [hm, crossPair_total (fun a b ↦ A a b) hr]

/-- A uniformly bounded coefficient may depend on the four indices. -/
theorem GaussianVector.fourth_weighted_sum (h : GaussianVector μ X A)
    (hr : ∀ i, ∑ j, |A i j| ≤ D) (he : 0 ≤ e)
    (w : I → I → I → I → ℝ) (hw : ∀ i j k l, |w i j k l| ≤ e) :
    |∑ i, ∑ j, ∑ k, ∑ l,
      (∫ ω, (X ω i * X ω j) * (X ω k * X ω l) ∂μ) * w i j k l| ≤
      3 * (Fintype.card I : ℝ) ^ 2 * D ^ 2 * e := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.fourth_sum hr) he)
  simp only [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ ↦ ?_))))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hw i j k l) (abs_nonneg _)

end ELU
