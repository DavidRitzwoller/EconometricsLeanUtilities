/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Asymptotics.NormalApproximation.WeightedBerryEsseen
public import ELU.Probability.Gaussian.Moments.GaussianProductThird
public import ELU.Probability.Gaussian.GramMatrices.WeightedGram
public import ELU.Probability.Distributions.CdfStandardization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Gaussian approximation to a weighted Gram entry

The same estimate applies to diagonal and off-diagonal entries. The
weights may have either sign. A common positive lower bound on the
variances is unnecessary since the third moment scales with the variance.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Real
namespace ELU

universe u

variable {Ω : Type u} {I : Type*} [MeasurableSpace Ω] [Finite I]
    {d : ℕ} {μ : Measure Ω} {G : Ω → Fin d → I → ℝ} {A : Matrix I I ℝ}
    {w : Fin d → ℝ} {C K : ℝ}

/-- Center the individual products and cancel the common divisor of the
sum and its standard deviation. -/
theorem standardize_weighted_average (hw : 0 < ∑ j, w j ^ 2) {v : ℝ} (hv : 0 < v)
    (p : Fin d → ℝ) (c : ℝ) :
    ((∑ j, w j * p j) / d - (∑ j, w j) / d * c) /
        √((∑ j, w j ^ 2) / (d : ℝ) ^ 2 * v) =
      (∑ j, w j * (p j - c)) / √((∑ j, w j ^ 2) * v) := by
  have := weight_dim_pos hw
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, Real.sqrt_div (mul_pos hw hv).le,
    sqrt_sq (by positivity), ← sub_div, sum_mul, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  field_simp

/-- Kolmogorov error after centering and standardizing the weighted Gram
entry by its mean and variance. -/
theorem GaussianArray.gram_cdf_error (h : GaussianArray μ G A 1)
    (hB : BerryEsseen.{u} C) (hc : 0 ≤ C)
    (i k : I) (ha : 0 < A i i) (hb : 0 < A k k)
    (hw : 0 < ∑ j, w j ^ 2) (hk : ∀ j, |w j / √(∑ l, w l ^ 2)| ≤ K)
    (x : ℝ) :
    |cdf (μ.map (fun ω ↦ ((∑ j, w j * (G ω j i * G ω j k)) / d -
        (∑ j, w j) / d * A i k) /
      √((∑ j, w j ^ 2) / (d : ℝ) ^ 2 * (A i i * A k k + A i k ^ 2)))) x -
      cdf (gaussianReal 0 1) x| ≤ C * (64 * K) := by
  have := h.joint.isProbabilityMeasure
  have hv : 0 < A i i * A k k + A i k ^ 2 := by positivity
  let X (j : Fin d) (ω : Ω) := G ω j i * G ω j k - A i k
  have hi : iIndepFun X μ :=
    (GaussianArray.indep_of_diagonal (v := fun _ ↦ 1) h).comp
      (fun _ z ↦ z i * z k - A i k) (by fun_prop)
  have hp (j : Fin d) := h.pair j i k
  have hm (j : Fin d) : (∫ ω, X j ω ∂μ) = 0 := by
    unfold X
    rw [integral_sub (hp j).product_moments.integrable (integrable_const _),
      (hp j).product_mean, integral_const, probReal_univ, one_smul, sub_self]
  have h3 (j : Fin d) : MemLp (X j) 3 μ :=
    ((hp j).product_moments 3 (by simp)).sub (memLp_const _)
  simp_rw [fun ω ↦ standardize_weighted_average hw hv (fun j ↦ G ω j i * G ω j k) (A i k)]
  exact hB.weighted hc hi h3 hm hv (fun j ↦ (hp j).product_centered_second)
    (by norm_num : (0 : ℝ) ≤ 64) (fun j ↦ (hp j).product_centered_third) hw hk x

/-- A two-sided tail error, uniform in the threshold. Both endpoints
belong to the event, even at zero. -/
theorem GaussianArray.gram_tail_error (h : GaussianArray μ G A 1)
    (hB : BerryEsseen.{u} C) (hc : 0 ≤ C)
    (i k : I) (ha : 0 < A i i) (hb : 0 < A k k)
    (hw : 0 < ∑ j, w j ^ 2) (hk : ∀ j, |w j / √(∑ l, w l ^ 2)| ≤ K)
    (δ : ℝ) :
    |μ.real {ω | δ ≤ |(∑ j, w j * (G ω j i * G ω j k)) / d|} -
      (gaussianReal ((∑ j, w j) / d * A i k)
        ((∑ j, w j ^ 2) / (d : ℝ) ^ 2 * (A i i * A k k + A i k ^ 2)).toNNReal).real
          {z | δ ≤ |z|}| ≤ 2 * (C * (64 * K)) := by
  have := h.joint.isProbabilityMeasure
  have := weight_dim_pos hw
  have hm (j : Fin d) := (h.pair j i k).product_moments.integrable
  refine gaussian_tail_error_of_standardized (X := fun ω ↦
    (∑ j, w j * (G ω j i * G ω j k)) / d) ?_ (by positivity)
    (h.gram_cdf_error hB hc i k ha hb hw hk) δ
  exact (integrable_finsetSum _ fun j _ ↦ (hm j).const_mul (w j)).aemeasurable.div_const _

end ELU
