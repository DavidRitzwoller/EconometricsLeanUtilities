/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.ConditionalApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Finite conditional Gaussian smoothing. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ProbabilityTheory Topology

namespace ELU

/-- The Gaussian mass gained over an interval is at most its length times peak density. -/
theorem stdGaussian_cdf_increment {a b : ℝ} (hab : a ≤ b) :
    cdf (gaussianReal 0 1) b ≤ cdf (gaussianReal 0 1) a + (b - a) / Real.sqrt (2 * Real.pi) := by
  rw [cdf_eq_real, cdf_eq_real]
  have hs : Iic b ⊆ Iic a ∪ Ioc a b := by
    intro x hx
    exact (le_or_gt x a).imp id fun h ↦ ⟨h, hx⟩
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ?_))
  let c := (Real.sqrt (2 * Real.pi))⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have h : ∫ x in Ioc a b, gaussianPDFReal 0 1 x ≤ ∫ _ in Ioc a b, c := by
    apply setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (integrableOn_const (measure_Ioc_lt_top.ne)) measurableSet_Ioc
    intro x _
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num)))
  rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab),
    smul_eq_mul] at h
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, div_eq_mul_inv]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal h)).trans
    (ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab) hc)).le

variable {Ω L : Type*} [MeasurableSpace Ω] [MeasurableSpace L]

/-- Compare two conditional CDFs outside an event where the threshold implication fails. -/
theorem conditional_cdf_le_of_event (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {Z : Ω → L} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    {A : Set Ω} (hA : MeasurableSet A) (x y : ℝ)
    (h : ∀ ω, X ω ≤ x → Y ω ≤ y ∨ ω ∈ A) :
    ∀ᵐ ω ∂μ, cdf (condDistrib X Z μ (Z ω)) x ≤
      cdf (condDistrib Y Z μ (Z ω)) y + (μ⟦A | MeasurableSpace.comap Z inferInstance⟧) ω := by
  have hi := (integrable_const (μ := μ) (1 : ℝ)).indicator (hX (measurableSet_Iic (a := x)))
  have hj := (integrable_const (μ := μ) (1 : ℝ)).indicator (hY (measurableSet_Iic (a := y)))
  have hk := (integrable_const (μ := μ) (1 : ℝ)).indicator hA
  have hm : μ⟦X ⁻¹' Iic x | MeasurableSpace.comap Z inferInstance⟧ ≤ᵐ[μ] μ[
      (Y ⁻¹' Iic y).indicator (fun _ ↦ (1 : ℝ)) + A.indicator (fun _ ↦ (1 : ℝ))
      | MeasurableSpace.comap Z inferInstance] := by
    apply condExp_mono hi (hj.add hk)
    apply ae_of_all
    intro ω
    have hh := h ω
    simp only [Pi.add_apply, indicator, mem_preimage, mem_Iic]
    split_ifs <;> norm_num
    grind
  filter_upwards [conditional_cdf_ae_eq μ X Z hX hZ x, conditional_cdf_ae_eq μ Y Z hY hZ y,
    hm, condExp_add hj hk (MeasurableSpace.comap Z inferInstance)] with ω hx hy hl ha
  exact hx.le.trans (hl.trans (ha.le.trans (add_le_add hy.symm.le le_rfl)))

/-- Uniform smoothing, with a single exceptional null set for all thresholds. -/
theorem conditional_gaussian_smoothing (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {Z : Ω → L} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᵐ ω ∂μ, kernelCdfDistance (condDistrib X Z μ) (gaussianReal 0 1) (Z ω) ≤
      kernelCdfDistance (condDistrib Y Z μ) (gaussianReal 0 1) (Z ω) +
      (μ⟦{u | δ < |X u - Y u|} | MeasurableSpace.comap Z inferInstance⟧) ω +
      δ / Real.sqrt (2 * Real.pi) := by
  let A := {u | δ < |X u - Y u|}
  have ha : MeasurableSet A := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (hX.sub hY))
  have hu (q : ℚ) := conditional_cdf_le_of_event μ hX hY hZ ha q (q + δ) (by
    intro u hx
    apply or_iff_not_imp_right.mpr
    intro h
    have hl := (abs_le.mp (le_of_not_gt (show ¬δ < |X u - Y u| from h))).1
    linarith)
  have hl (q : ℚ) := conditional_cdf_le_of_event μ hY hX hZ ha (q - δ) q (by
    intro u hy
    apply or_iff_not_imp_right.mpr
    intro h
    have hr := (abs_le.mp (le_of_not_gt (show ¬δ < |X u - Y u| from h))).2
    linarith)
  filter_upwards [ae_all_iff.mpr hu, ae_all_iff.mpr hl] with ω upper lower
  rw [kernelCdfDistance_eq_rational]
  apply ciSup_le
  intro q
  let ν := condDistrib Y Z μ (Z ω)
  let G := gaussianReal 0 1
  have bound (t : ℝ) : |cdf ν t - cdf G t| ≤
      kernelCdfDistance (condDistrib Y Z μ) G (Z ω) :=
    le_ciSup (f := fun x ↦ |cdf ν x - cdf G x|)
      ⟨1, by rintro _ ⟨x, rfl⟩; exact abs_cdf_sub_cdf_le_one _ _ _⟩ t
  have up := stdGaussian_cdf_increment (show (q : ℝ) ≤ q + δ by linarith)
  have lo := stdGaussian_cdf_increment (show (q : ℝ) - δ ≤ q by linarith)
  rw [add_sub_cancel_left] at up
  rw [sub_sub_cancel] at lo
  apply abs_le.mpr
  constructor
  · linarith only [lower q, (abs_le.mp (bound (q - δ))).1, lo]
  · linarith only [upper q, (abs_le.mp (bound (q + δ))).2, up]

end ELU
