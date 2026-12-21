/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Concentration.GaussianCoordinateTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian false negatives at a two-sided threshold

Weight the probability of missing a signal by its absolute size.
Use the signal size for a weak signal and the centered Gaussian
tail for a signal larger than twice the threshold.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace ELU

variable {u v C δ : ℝ}

theorem gaussianReal_centered_tail (hc : 0 < C) (hv : v ≤ C) (hδ : 0 ≤ δ) :
    (gaussianReal 0 v.toNNReal).real {z | δ ≤ |z|} ≤ 2 * exp (-(δ ^ 2) / (2 * C)) := by
  apply gaussian_abs_tail (X := id) IsGaussian.hasGaussianLaw_id _ hc _ hδ
  · exact integral_id_gaussianReal
  · rw [variance_id_gaussianReal, Real.coe_toNNReal']
    exact max_le hv hc.le

theorem gaussianReal_miss_eq (u v δ : ℝ) :
    1 - (gaussianReal u v.toNNReal).real {z | δ ≤ |z|} =
      (gaussianReal u v.toNNReal).real {z | |z| < δ} := by
  have hm : MeasurableSet {z : ℝ | δ ≤ |z|} := measurableSet_le measurable_const (by fun_prop)
  rw [← probReal_compl_eq_one_sub hm]
  congr 1
  ext z
  simp

theorem gaussianReal_miss (hc : 0 < C) (hv : v ≤ C) (hu : 2 * δ ≤ |u|) :
    1 - (gaussianReal u v.toNNReal).real {z | δ ≤ |z|} ≤
      2 * exp (-(u ^ 2) / (8 * C)) := by
  have h := gaussianReal_centered_tail hc hv (by positivity : 0 ≤ |u| / 2)
  rw [div_pow, sq_abs, show -(u ^ 2 / 2 ^ 2) / (2 * C) = -(u ^ 2) / (8 * C)
    by ring] at h
  have hm : (gaussianReal u v.toNNReal).map (fun z ↦ z - u) = gaussianReal 0 v.toNNReal := by
    rw [gaussianReal_map_sub_const, sub_self]
  rw [← hm, measureReal_def, Measure.map_apply (by fun_prop)
    (measurableSet_le measurable_const (show Measurable (fun z : ℝ ↦ |z|) by fun_prop))] at h
  rw [gaussianReal_miss_eq]
  refine (measureReal_mono ?_).trans h
  intro z hz
  change |z| < δ at hz
  change |u| / 2 ≤ |z - u|
  rw [abs_sub_comm]
  linarith only [hu, hz, abs_sub_abs_le_abs_sub u z]

theorem gaussianReal_miss_mass (hc : 0 < C) (hv : v ≤ C) (hδ : 0 ≤ δ) (u : ℝ) :
    |u| * (1 - (gaussianReal u v.toNNReal).real {z | δ ≤ |z|}) ≤ 2 * δ + 4 * √C := by
  rcases le_total |u| (2 * δ) with hu | hu
  · exact (mul_le_of_le_one_right (abs_nonneg u)
      (sub_le_self _ measureReal_nonneg)).trans (hu.trans (le_add_of_nonneg_right (by positivity)))
  have h := gaussianReal_miss hc hv hu
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans
    (le_add_of_nonneg_of_le (by positivity) ?_)
  have hs : 0 < √C := by positivity
  have he : |u| / (2 * √C) ≤ exp (u ^ 2 / (8 * C)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    have hi := sq_nonneg (|u| / (2 * √C) - 1)
    rw [sub_sq, div_pow, mul_pow, sq_abs, sq_sqrt hc.le] at hi
    field_simp at hi ⊢
    linarith only [hi, mul_pos hc hs]
  rw [neg_div, exp_neg]
  calc
    _ = 4 * √C * (|u| / (2 * √C) / exp (u ^ 2 / (8 * C))) := by field_simp; norm_num
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (exp_pos _)).mpr he)

/-- A threshold at least three quarters of the logarithmic scale
absorbs the leading factor two once the log is sufficiently large. -/
theorem gaussianReal_log_tail {a η : ℝ} (ha : 0 < a) (hv : 0 < v) (hη : 0 < η)
    (hl : 16 * log 2 / η ≤ log a⁻¹)
    (hδ : 3 / 4 * √(2 * η * v * log a⁻¹) ≤ δ) :
    (gaussianReal 0 v.toNNReal).real {z | δ ≤ |z|} ≤ a ^ (η / 2) := by
  have hl' : 16 * log 2 ≤ log a⁻¹ * η := (div_le_iff₀ hη).mp hl
  have ht : 0 < log a⁻¹ := lt_of_lt_of_le
    (div_pos (mul_pos (by norm_num) (log_pos (by norm_num))) hη) hl
  have hp : 0 ≤ δ := le_trans (by positivity) hδ
  have hs := pow_le_pow_left₀ (by positivity) hδ 2
  rw [mul_pow, sq_sqrt (by positivity)] at hs
  refine (gaussianReal_centered_tail hv le_rfl hp).trans ?_
  rw [rpow_def_of_pos ha]
  have he : log 2 + -(δ ^ 2) / (2 * v) ≤ log a * (η / 2) := by
    rw [log_inv] at hs hl'
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    linarith only [hs, mul_le_mul_of_nonneg_right hl' hv.le]
  exact (show 2 * exp (-(δ ^ 2) / (2 * v)) = exp (log 2 + -(δ ^ 2) / (2 * v))
    by rw [exp_add, exp_log (by norm_num : (0 : ℝ) < 2)]).trans_le (exp_le_exp.mpr he)

end ELU
