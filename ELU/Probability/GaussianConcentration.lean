/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.GaussianSmoothing
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Concentration under a uniform Gaussian CDF approximation

The inverse quadratic weight is a special case of the test functions in
Bolthausen (1982), Lemma 2 with k = 0. A direct scale recursion gives
nonoptimal constants and works in the presence of atoms.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
namespace ELU

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {D : ℝ}

/-- Half-open intervals permit atoms at either endpoint. -/
theorem gaussian_interval_concentration
    (h : ∀ t, |cdf ν t - cdf (gaussianReal 0 1) t| ≤ D) {a b : ℝ} (hab : a ≤ b) :
    ν.real (Ioc a b) ≤ 2*D + (b-a) := by
  have he : ν.real (Ioc a b) = cdf ν b - cdf ν a := by
    rw [cdf_eq_real, cdf_eq_real, ← measureReal_sdiff (Iic_subset_Iic.mpr hab) measurableSet_Iic]
    congr 1
    ext x
    simp [and_comm]
  have hi := stdGaussian_cdf_increment hab
  have hd : (b-a) / Real.sqrt (2 * Real.pi) ≤ b-a :=
    div_le_self (sub_nonneg.mpr hab) (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))
  linarith only [he,hi,hd,(abs_le.mp (h a)).1,(abs_le.mp (h b)).2]

/-- Expected inverse quadratic weight at any location x and positive scale b.
The convention is (x − y) / b, so the scale has the same units as the data. -/
theorem gaussian_inverse_quadratic
    (h : ∀ t, |cdf ν t - cdf (gaussianReal 0 1) t| ≤ D) (x : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ y, 1 / (1 + ((x-y)/b)^2) ∂ν) ≤ 3*D + 18*b := by
  let W (r y : ℝ) := 1 / (1 + ((x-y)/r)^2)
  let E (r : ℝ) := ∫ y, W r y ∂ν
  have hw (r y) : W r y ≤ 1 := div_le_self zero_le_one (le_add_of_nonneg_right (sq_nonneg _))
  have hp (r y) : 0 ≤ W r y := by unfold W; positivity
  have hi (r) : Integrable (W r) ν := by
    apply (integrable_const (1:ℝ)).mono'
    · apply Measurable.aestronglyMeasurable
      unfold W
      fun_prop
    exact Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp r y)]
      exact hw r y
  have step (r : ℝ) (hr : 0 < r) : E r ≤ 2*D + 6*r + (1/3)*E (2*r) := by
    let A := Ioc (x-3*r) (x+3*r)
    have ha : MeasurableSet A := measurableSet_Ioc
    have hm : ν.real A ≤ 2*D + 6*r := by
      simpa only [show x+3*r-(x-3*r) = 6*r by ring] using
        gaussian_interval_concentration h (show x-3*r ≤ x+3*r by linarith)
    apply le_trans _ (add_le_add hm le_rfl)
    have ia : Integrable (A.indicator (1 : ℝ → ℝ)) ν :=
      (integrable_const (1:ℝ)).indicator ha
    have ib := (hi (2*r)).const_mul ((1:ℝ)/3)
    unfold E
    rw [← integral_indicator_one ha, ← integral_const_mul,
      ← integral_add ia ib]
    apply integral_mono (hi _) (ia.add ib)
    intro y
    simp only [Pi.add_apply]
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy, Pi.one_apply]
      exact (hw r y).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (hp _ _)))
    rw [indicator_of_notMem hy, zero_add]
    have hs : 9 ≤ ((x-y)/r)^2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      change ¬ (x-3*r < y ∧ y ≤ x+3*r) at hy
      rcases le_or_gt y (x-3*r) with hl | hl
      · nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 3*r)
          (show 3*r ≤ x-y by linarith) 2]
      · have hu := lt_of_not_ge (fun he ↦ hy ⟨hl,he⟩)
        nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 3*r)
          (show 3*r ≤ y-x by linarith) 2]
    unfold W
    rw [show (x-y)/(2*r) = ((x-y)/r)/2 by ring, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hs]
  let T := {z : ℝ | ∃ r : ℝ, 0 < r ∧ z = E r - (3*D + 18*r)}
  have hd := (abs_nonneg _).trans (h 0)
  have ht : BddAbove T := by
    refine ⟨1,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    apply le_trans (sub_le_self _ (by positivity))
    simpa using integral_mono (hi r) (integrable_const (1:ℝ)) (hw r)
  have hu (r : ℝ) (hr : 0 < r) : E r - (3*D + 18*r) ≤ sSup T :=
    le_csSup ht ⟨r,hr,rfl⟩
  have hs : sSup T ≤ (1/3) * sSup T := by
    apply csSup_le (show T.Nonempty from ⟨_,b,hb,rfl⟩)
    rintro _ ⟨r,hr,rfl⟩
    linarith only [step r hr,hu (2*r) (by positivity)]
  change E b ≤ _
  linarith only [hs,hu b hb]

/-- Concentration at an earlier observation. Given the information G at
that observation, the remaining mean square displacement is at most twice
the squared scale. No independence or conditional centering is required. -/
theorem gaussian_inverse_quadratic_cond {Ω : Type*} {G : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hg : G ≤ m) (hx : Measurable[G] X) (hy : Measurable Y)
    (h : ∀ t, |cdf (μ.map Y) t - cdf (gaussianReal 0 1) t| ≤ D) (x : ℝ) {b : ℝ}
    (hb : 0 < b) (hi : Integrable (fun w ↦ (Y w - X w) ^ 2) μ)
    (hq : ∀ᵐ w ∂μ, μ[(fun u ↦ (Y u - X u) ^ 2) | G] w ≤ 2 * b ^ 2) :
    (∫ w, 1 / (1 + ((x-X w)/b)^2) ∂μ) ≤ 60*D + 360*b := by
  let W (y : ℝ) := 1 / (1 + ((x-y)/b)^2)
  let Q (w : Ω) := (Y w - X w)^2
  have hw : Measurable W := by unfold W; fun_prop
  have hp (y) : 0 ≤ W y := by unfold W; positivity
  have hs (Z : Ω → ℝ) : ∀ᵐ w ∂μ, ‖W (Z w)‖ ≤ 1 := by
    refine Filter.Eventually.of_forall fun w ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hp _)]
    exact div_le_self zero_le_one (le_add_of_nonneg_right (sq_nonneg _))
  have hm := (hw.comp hx).mono hg le_rfl
  have ix : Integrable (fun w ↦ W (X w)) μ :=
    (integrable_const _).mono' hm.aestronglyMeasurable (hs X)
  have iy : Integrable (fun w ↦ W (Y w)) μ :=
    (integrable_const _).mono' (hw.comp hy).aestronglyMeasurable (hs Y)
  have iq : Integrable ((W ∘ X) * Q) μ := hi.bdd_mul hm.aestronglyMeasurable (hs X)
  have he : (∫ w, ((W ∘ X) * Q) w ∂μ) ≤ (2*b^2) * ∫ w, W (X w) ∂μ := by
    rw [← integral_condExp hg, ← integral_const_mul]
    apply integral_mono_ae integrable_condExp (ix.const_mul _)
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hw.comp hx).stronglyMeasurable
      iq hi,hq] with w he hle
    rw [he, Pi.mul_apply, mul_comm (2*b^2)]
    exact mul_le_mul_of_nonneg_left hle (hp _)
  have hu : (∫ w, W (Y w) ∂μ) ≤ 3*D + 18*b := by
    have : IsProbabilityMeasure (μ.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).2 inferInstance
    rw [← integral_map hy.aemeasurable hw.aestronglyMeasurable]
    exact gaussian_inverse_quadratic h x hb
  have ht : 4*b^2 * (∫ w, W (X w) ∂μ) ≤
      40*b^2 * (∫ w, W (Y w) ∂μ) + ∫ w, ((W ∘ X) * Q) w ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iy.const_mul _) iq]
    apply integral_mono (ix.const_mul _) ((iy.const_mul _).add iq)
    intro w
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
    rcases le_total (4*b^2) (Q w) with hl | hl
    · exact (mul_le_mul_of_nonneg_right hl (hp _)).trans
        ((mul_comm _ _).le.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (hp _))))
    have hd : ((Y w - X w)/b)^2 ≤ 4 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      exact hl
    have hxy : W (X w) ≤ 10 * W (Y w) := by
      unfold W
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
        show (x-Y w)/b = (x-X w)/b - (Y w-X w)/b by ring]
      nlinarith only [hd,sq_nonneg ((x-X w)/b + (Y w-X w)/b),sq_nonneg ((x-X w)/b)]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (hp _) (sq_nonneg _))
    nlinarith only [mul_le_mul_of_nonneg_left hxy (sq_nonneg b)]
  change (∫ w, W (X w) ∂μ) ≤ _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < b^2)
  linarith only [he,ht,mul_le_mul_of_nonneg_left hu (sq_nonneg b)]

end ELU
