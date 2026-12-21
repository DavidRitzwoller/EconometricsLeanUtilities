/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.GaussianSmoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A uniform scale estimate for the standard Gaussian

Integrating the density over the interval between x and ax gives
a Lipschitz bound near unit scale. The constant is not optimized.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
namespace ELU

/-- The first absolute moment integrand is bounded at every point. -/
theorem gaussian_density_weight (y : ℝ) :
    |y| * gaussianPDFReal 0 1 y ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,neg_div,Real.exp_neg]
  rw [mul_left_comm]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  refine le_trans ?_ (Real.add_one_le_exp _)
  nlinarith only [sq_nonneg (|y| - 1),sq_abs y]

/-- An interval away from zero has Gaussian mass at most its length
times an inverse-distance bound. -/
theorem gaussian_interval_scale {a b d : ℝ} (hab : a ≤ b) (hd : 0 < d)
    (hy : ∀ y ∈ Ioc a b, d ≤ 2 * |y|) :
    cdf (gaussianReal 0 1) b ≤ cdf (gaussianReal 0 1) a +
      (b - a) * (2 * (Real.sqrt (2 * Real.pi))⁻¹ / d) := by
  rw [cdf_eq_real,cdf_eq_real]
  have hs : Iic b ⊆ Iic a ∪ Ioc a b :=
    fun x hx ↦ (le_or_gt x a).imp id fun h ↦ ⟨h,hx⟩
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  let c := 2 * (Real.sqrt (2 * Real.pi))⁻¹ / d
  have h : ∫ x in Ioc a b, gaussianPDFReal 0 1 x ≤ ∫ _ in Ioc a b, c := by
    apply setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
    intro x hx
    apply (le_div_iff₀ hd).mpr
    have hn : 0 ≤ gaussianPDFReal 0 1 x := by unfold gaussianPDFReal; positivity
    nlinarith only [mul_le_mul_of_nonneg_right (hy x hx) hn,gaussian_density_weight x]
  rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab),
    smul_eq_mul] at h
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal h)).trans
    (ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab) (by unfold c; positivity))).le

/-- A uniform bound for changing scale, valid for every a ≥ 1/2. -/
theorem gaussian_scale_error {a : ℝ} (ha : 1 / 2 ≤ a) (x : ℝ) :
    |cdf (gaussianReal 0 1) (a * x) - cdf (gaussianReal 0 1) x| ≤
      |a - 1| * (2 * (Real.sqrt (2 * Real.pi))⁻¹) := by
  by_cases hx : x = 0
  · rw [hx,mul_zero,sub_self,abs_zero]
    positivity
  have hd := abs_pos.mpr hx
  have hdist (y : ℝ) (h : x ≤ y ∧ y ≤ a*x ∨ a*x ≤ y ∧ y ≤ x) : |x| ≤ 2 * |y| := by
    rcases le_total 0 x with h' | h'
    · rw [abs_of_nonneg h']
      rcases h with h | h <;> nlinarith [le_abs_self y]
    · rw [abs_of_nonpos h']
      rcases h with h | h <;> nlinarith [neg_le_abs y]
  have he : |a*x - x| * (2 * (Real.sqrt (2 * Real.pi))⁻¹ / |x|) =
      |a-1| * (2 * (Real.sqrt (2 * Real.pi))⁻¹) := by
    rw [show a*x-x = (a-1)*x by ring,abs_mul]
    field_simp
  rw [← he]
  rcases le_total x (a*x) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr ((cdf (gaussianReal 0 1)).mono h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact sub_le_iff_le_add'.mpr (gaussian_interval_scale h hd fun y hy ↦
      hdist y (.inl ⟨hy.1.le,hy.2⟩))
  · rw [abs_sub_comm,abs_sub_comm (a*x),
      abs_of_nonneg (sub_nonneg.mpr ((cdf (gaussianReal 0 1)).mono h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact sub_le_iff_le_add'.mpr (gaussian_interval_scale h hd fun y hy ↦
      hdist y (.inr ⟨hy.1.le,hy.2⟩))

end ELU
