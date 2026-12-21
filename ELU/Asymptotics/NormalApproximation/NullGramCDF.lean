/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.Comparison.GaussianGramApproximation
public import ELU.Probability.Gaussian.Arrays.GaussianLocationScale
public import ELU.Probability.Gaussian.Arrays.GaussianRotation

/-!
# Normal approximation for row inner products at a reference variance
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Real
namespace ELU

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
  {v w c e : ℝ}

/-- A relative variance error controls all cutoffs, with no restriction on
the size of the reference variance. -/
theorem cdf_error_at_reference [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hx : AEMeasurable X μ) (hw : 0 < w) (hv : 0 < v)
    (hc : 0 < c) (hc1 : c ≤ 1) (hr : c ≤ w / v)
    (h : ∀ y, |cdf (μ.map (fun ω ↦ X ω / √w)) y - cdf (gaussianReal 0 1) y| ≤ e)
    (x : ℝ) :
    |μ.real {ω | X ω ≤ x * √v} - cdf (gaussianReal 0 1) x| ≤
      e + (2 * c)⁻¹ * |w / v - 1| := by
  have := (Measure.isProbabilityMeasure_map_iff hx).mpr inferInstance
  have he : μ.real {ω | X ω ≤ x * √v} = cdf (μ.map X) (x * √v) := by
    rw [cdf_eq_real, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hx measurableSet_Iic]
    rfl
  rw [he, cdf_standardize hx 0 (sqrt_pos.mpr hw)]
  simp only [sub_zero]
  refine (abs_sub_le _ (cdf (gaussianReal 0 1) (x * √v / √w)) _).trans
    (add_le_add (h _) ?_)
  have hs := gaussian_cdf_location_scale (x * √v) 0 0 (sqrt_pos.mpr hw) (sqrt_pos.mpr hv)
  rw [sub_zero, mul_div_cancel_right₀ _ (sqrt_pos.mpr hv).ne', sub_zero,
    abs_zero, zero_div, zero_add] at hs
  exact hs.trans (abs_log_sqrt_ratio_le hw hv hc hc1 hr)

variable {I : Type*} [Finite I] {d : ℕ} {X : Ω → Fin d → I → ℝ}
  {A : Matrix I I ℝ} {B : Matrix (Fin d) (Fin d) ℝ} {C K : ℝ}

/-- Rotate the column covariance, use the weighted product bound, then
replace the true variance by the reference variance. -/
theorem GaussianArray.null_gram_cdf_error (h : GaussianArray μ X A B)
    (hb : B.PosDef) (hB : BerryEsseen.{u} C) (hC : 0 ≤ C)
    (i k : I) (hi : A i i = 1) (hk : A k k = 1) (hz : A i k = 0)
    (hs : 0 < ∑ j, hb.1.eigenvalues j ^ 2)
    (hu : ∀ j, |hb.1.eigenvalues j / √(∑ l, hb.1.eigenvalues l ^ 2)| ≤ K)
    (hv : 0 < v) (hc : 0 < c) (hc1 : c ≤ 1)
    (hr : c ≤ ((∑ j, hb.1.eigenvalues j ^ 2) / (d : ℝ) ^ 2) / v)
    (x : ℝ) :
    |μ.real {ω | (∑ j, X ω j i * X ω j k) / d ≤ x * √v} - cdf (gaussianReal 0 1) x| ≤
      C * (64 * K) + (2 * c)⁻¹ * |((∑ j, hb.1.eigenvalues j ^ 2) / (d : ℝ) ^ 2) / v - 1| := by
  have := h.joint.isProbabilityMeasure
  have hd := weight_dim_pos hs
  obtain ⟨G, hg, _, he⟩ := h.weighted_gram hb
  simp_rw [fun ω ↦ he ω i k]
  have hm (j : Fin d) := (hg.pair j i k).product_moments.integrable
  refine cdf_error_at_reference (X := fun ω ↦
    (∑ j, hb.1.eigenvalues j * (G ω j i * G ω j k)) / d)
    ?_ (by positivity) hv hc hc1 hr ?_ x
  · exact (integrable_finsetSum _ fun j _ ↦
      (hm j).const_mul (hb.1.eigenvalues j)).aemeasurable.div_const _
  · intro y
    simpa only [hi, hk, hz, mul_zero, sub_zero, one_mul, zero_pow (by decide : 2 ≠ 0),
      add_zero, mul_one] using hg.gram_cdf_error hB hC i k (by rw [hi]; exact zero_lt_one)
        (by rw [hk]; exact zero_lt_one) hs hu y

end ELU
