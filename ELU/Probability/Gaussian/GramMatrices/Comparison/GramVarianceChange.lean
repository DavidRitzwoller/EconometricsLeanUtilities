/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianLocationScale
public import ELU.Probability.Gaussian.GramMatrices.WeightedGram
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perturbation of the mean and variance of a weighted Gram entry

The estimates hold up to perfect correlation. Only the marginal
variances need positive lower bounds.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set Real
namespace ELU

variable {d : ℕ} {a b c s t u R z : ℝ} {w : Fin d → ℝ}

theorem gram_factor_lower (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) (c : ℝ) :
    1 / 4 ≤ a * b + c ^ 2 := by
  nlinarith [mul_le_mul ha hb (by norm_num) (by linarith), sq_nonneg c]

theorem gram_factor_change (hb : |b| ≤ 2) (hs : |s| ≤ 2) (hc : |c| ≤ 2) (hu : |u| ≤ 2)
    (hx : |a - s| ≤ R) (hy : |b - t| ≤ R) (hz : |c - u| ≤ R) :
    |a * b + c ^ 2 - (s * t + u ^ 2)| ≤ 8 * R := by
  have hr := (abs_nonneg _).trans hx
  have he : |c + u| ≤ 4 := (abs_add_le _ _).trans (by linarith)
  rw [show a * b + c ^ 2 - (s * t + u ^ 2) =
    (a - s) * b + s * (b - t) + (c - u) * (c + u) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_mul]
  linarith only [mul_le_mul hx hb (abs_nonneg _) hr, mul_le_mul hs hy (abs_nonneg _)
    (by norm_num), mul_le_mul hz he (abs_nonneg _) hr]

theorem log_sqrt_scale_change (hz : 0 < z) (ha : 1 / 4 ≤ a) (hb : 1 / 4 ≤ b) :
    |log (√(z * a) / √(z * b))| ≤ 2 * |a - b| := by
  have hp : 0 < a := by linarith
  have hq : 0 < b := by linarith
  have hd (x : ℝ) (hx : x ∈ Set.Ici (1 / 4 : ℝ)) :
      HasDerivWithinAt log x⁻¹ (Ici (1 / 4)) x :=
    (hasDerivAt_log (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hx).ne').hasDerivWithinAt
  have he (x : ℝ) (hx : x ∈ Set.Ici (1 / 4 : ℝ)) : ‖x⁻¹‖ ≤ 4 := by
    have h : 1 / 4 ≤ x := hx
    rw [norm_eq_abs, abs_of_pos (by positivity)]
    simpa using one_div_le_one_div_of_le (by norm_num) h
  have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd he
    (convex_Ici _) (show b ∈ Set.Ici (1 / 4) from hb) (show a ∈ Set.Ici (1 / 4) from ha)
  rw [norm_eq_abs, norm_eq_abs] at hl
  rw [sqrt_mul hz.le, sqrt_mul hz.le, mul_div_mul_left _ _ (sqrt_pos.mpr hz).ne',
    log_div (by positivity) (by positivity), log_sqrt hp.le, log_sqrt hq.le,
    ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem gram_location_change (hw : 0 < ∑ j, w j ^ 2) (hz : 1 / 4 ≤ z)
    (hc : |c - u| ≤ R) :
    |(∑ j, w j) / d * c - (∑ j, w j) / d * u| /
      √((∑ j, w j ^ 2) / (d : ℝ) ^ 2 * z) ≤ 2 * √d * R := by
  have hd : (0 : ℝ) < d := by exact_mod_cast weight_dim_pos hw
  have he : |∑ j, w j| ≤ √d * √(∑ j, w j ^ 2) := by
    rw [← sqrt_mul (Nat.cast_nonneg _)]
    apply le_sqrt_of_sq_le
    simpa only [sq_abs, card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := univ) (f := w))
  have hr := (abs_nonneg _).trans hc
  have hs : 1 / 2 ≤ √z := le_sqrt_of_sq_le (by linarith)
  rw [← mul_sub, abs_mul, abs_div, abs_of_pos hd, sqrt_mul (by positivity),
    sqrt_div hw.le, sqrt_sq hd.le, div_le_iff₀ (by positivity)]
  refine (mul_le_mul (div_le_div_of_nonneg_right he hd.le) hc (abs_nonneg _)
    (by positivity)).trans ?_
  calc
    _ = 2 * √d * R * (√(∑ j, w j ^ 2) / d * (1/2)) := by ring
    _ ≤ _ := by gcongr

end ELU
