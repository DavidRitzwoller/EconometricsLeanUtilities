/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.GaussianSmoothing
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Gaussian approximation after a perturbation with a fourth moment -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
namespace ELU

/-- A common bound on the fifth power of the CDF error of Y and on the
fourth moment of X − Y gives a fifth-power bound for X. -/
theorem gaussian_transfer_fourth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hi : Integrable (fun w ↦ ((X w - Y w) ^ 2) ^ 2) μ) {r : ℝ}
    (hm : (∫ w, ((X w - Y w) ^ 2) ^ 2 ∂μ) ≤ r)
    (hc : ∀ t, |cdf (μ.map Y) t - cdf (gaussianReal 0 1) t| ^ 5 ≤ r) (x : ℝ) :
    |cdf (μ.map X) x - cdf (gaussianReal 0 1) x| ^ 5 ≤ 3 ^ 5 * r := by
  let d := |cdf (μ.map X) x - cdf (gaussianReal 0 1) x| / 3
  have hd : 0 ≤ d := by unfold d; positivity
  by_contra! he
  have hr : r < d ^ 5 := by unfold d; linarith only [he]
  have hd' : 0 < d := lt_of_not_ge fun hn ↦ by
    rw [le_antisymm hn hd] at hr
    norm_num at hr
    exact (not_lt_of_ge ((integral_nonneg fun _ ↦ sq_nonneg _).trans hm)) hr
  have hY (t) := abs_lt.mp (show |cdf (μ.map Y) t - cdf (gaussianReal 0 1) t| < d from
    lt_of_not_ge fun h ↦ (not_lt_of_ge (pow_le_pow_left₀ hd h 5)) ((hc t).trans_lt hr))
  let A := {w | d ^ 4 ≤ ((X w - Y w) ^ 2) ^ 2}
  have hA : μ.real A < d := by
    have H : d ^ 4 * μ.real A < d ^ 5 :=
      (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hi (d ^ 4)).trans_lt (hm.trans_lt hr)
    rw [pow_succ d 4] at H
    exact lt_of_mul_lt_mul_left H (by positivity)
  have hb (w) (hw : w ∉ A) : -d < X w - Y w ∧ X w - Y w < d := by
    apply abs_lt.mp
    by_contra! h
    apply hw
    change d ^ 4 ≤ ((X w - Y w) ^ 2) ^ 2
    simpa only [pow_mul,even_two.pow_abs,show 4 = 2 * 2 by rfl] using
      pow_le_pow_left₀ hd h 4
  have h1 : cdf (μ.map X) x ≤ cdf (μ.map Y) (x+d) + μ.real A := by
    rw [cdf_eq_real,cdf_eq_real,measureReal_def,measureReal_def,
      Measure.map_apply hx measurableSet_Iic,Measure.map_apply hy measurableSet_Iic]
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro w hw
    change X w ≤ x at hw
    exact or_iff_not_imp_right.mpr fun h ↦ show Y w ≤ x+d by linarith [(hb w h).1]
  have h2 : cdf (μ.map Y) (x-d) ≤ cdf (μ.map X) x + μ.real A := by
    rw [cdf_eq_real,cdf_eq_real,measureReal_def,measureReal_def,
      Measure.map_apply hy measurableSet_Iic,Measure.map_apply hx measurableSet_Iic]
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro w hw
    change Y w ≤ x-d at hw
    exact or_iff_not_imp_right.mpr fun h ↦ show X w ≤ x by linarith [(hb w h).2]
  have hg : d / Real.sqrt (2 * Real.pi) ≤ d :=
    div_le_self hd (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))
  have hl := stdGaussian_cdf_increment (sub_le_self x hd)
  have hu := stdGaussian_cdf_increment (le_add_of_nonneg_right (a := x) hd)
  rw [sub_sub_cancel] at hl
  rw [add_sub_cancel_left] at hu
  have hh : |cdf (μ.map X) x - cdf (gaussianReal 0 1) x| < 3 * d := by
    exact abs_lt.mpr ⟨by linarith only [h2,hA,hg,hl,(hY (x-d)).1],
      by linarith only [h1,hA,hg,hu,(hY (x+d)).2]⟩
  unfold d at hh
  linarith only [hh]

end ELU
