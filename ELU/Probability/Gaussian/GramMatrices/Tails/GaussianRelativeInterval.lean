/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.GaussianScale
public import ELU.Probability.GaussianTaylor
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Gaussian intervals compared with an adjacent tail
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
namespace ELU

/-- A point in the interval where the density equals its average value. -/
theorem gaussian_interval_average {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, (gaussianReal 0 1).real (Ioc a b) =
      gaussianPDFReal 0 1 x * (b - a) := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (cdf (gaussianReal 0 1))
    (gaussianPDFReal 0 1) hab (fun x _ ↦ (gaussian_cdf_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ gaussian_cdf_deriv x)
  refine ⟨x,hx,?_⟩
  rw [(eq_div_iff (sub_pos.mpr hab).ne').mp he, cdf_eq_real, cdf_eq_real,
    ← measureReal_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic]
  congr 1
  ext t
  simp [and_comm]

/-- Comparing the two density values in the mean value formula. -/
theorem gaussian_density_shift {x y : ℝ} (h : x < y) :
    gaussianPDFReal 0 1 x ≤ gaussianPDFReal 0 1 y + (y - x) := by
  obtain ⟨z,_,he⟩ := exists_hasDerivAt_eq_slope (gaussianPDFReal 0 1)
    (fun t ↦ -t * gaussianPDFReal 0 1 t) h
    (fun t _ ↦ (gaussian_density_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ gaussian_density_deriv t)
  have hl : z * gaussianPDFReal 0 1 z ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_abs_self z) (gaussianPDFReal_nonneg _ _ _)).trans
      ((gaussian_density_weight z).trans gaussian_peak_le_one)
  have hi := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h.le)
  linarith only [hi, (eq_div_iff (sub_pos.mpr h).ne').mp he]

/-- A small multiple of the right tail plus a quadratic error. The
uniform length bound holds simultaneously, including far from the origin. -/
theorem gaussian_relative_interval {a b α : ℝ} (hab : a < b) (ha : 0 < α) :
    (gaussianReal 0 1).real (Ioc a b) ≤ min (b - a)
      (α * (gaussianReal 0 1).real (Ioi b) + (1 + α⁻¹) * (b - a) ^ 2) := by
  obtain ⟨x,hx,he⟩ := gaussian_interval_average hab
  have hw := sub_pos.mpr hab
  rw [he]
  apply le_min
  · apply mul_le_of_le_one_left hw.le
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (by nlinarith [sq_nonneg x]))).trans gaussian_peak_le_one
  let c := b + α⁻¹ * (b - a)
  have hbc : b < c := by unfold c; exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨y,hy,hf⟩ := gaussian_interval_average hbc
  have hm : gaussianPDFReal 0 1 y * (b - a) ≤ α * (gaussianReal 0 1).real (Ioi b) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (measureReal_mono (show Ioc b c ⊆ Ioi b from fun _ h ↦ h.1)) ha.le)
    rw [hf]
    unfold c
    apply le_of_eq
    field_simp
    ring
  have hd := gaussian_density_shift (hx.2.trans hy.1)
  have ht : gaussianPDFReal 0 1 x ≤ gaussianPDFReal 0 1 y + (c - a) := by
    linarith only [hd,hx.1,hy.2]
  refine (mul_le_mul_of_nonneg_right ht hw.le).trans ?_
  rw [add_mul]
  exact add_le_add hm (by unfold c; exact le_of_eq (by ring))

end ELU
