/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.Comparison.GaussianGramScale
public import ELU.Probability.Gaussian.Likelihood.VarianceTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tail perturbation in scale and covariance coordinates

After the rotation the variances are the scale plus and minus the
covariance. Near independence the common scale is the only linear term.
-/

@[expose] public section
open MeasureTheory Real
namespace ELU

variable {d : ℕ} {a c s t b R L : ℝ} (w : Fin d → ℝ) (δ : ℝ)

theorem gram_variance_steps (hb : 0 < b) (ha : b ≤ a - |c|) (hs : b ≤ s - |t|)
    (hr : |s - a| + |t - c| ≤ R) :
    VarianceStep (a + c) (s + t) (R / b) ∧ VarianceStep (a - c) (s - t) (R / b) := by
  constructor
  · apply varianceStep_of_lower hb (by linarith [neg_le_abs c]) (by linarith [neg_le_abs t])
    rw [div_mul_cancel₀ R hb.ne', show s + t - (a + c) = s - a + (t - c) by ring]
    exact (abs_add_le _ _).trans hr
  · apply varianceStep_of_lower hb (by linarith [le_abs_self c]) (by linarith [le_abs_self t])
    rw [div_mul_cancel₀ R hb.ne', show s - t - (a - c) = s - a - (t - c) by ring]
    exact (abs_sub _ _).trans hr

theorem gaussianGramTail_change (hd : 1 ≤ d) (hb : 0 < b)
    (ha : b ≤ a - |c|) (hs : b ≤ s - |t|) (hr : |s - a| + |t - c| ≤ R) :
    |gaussianGramTail w δ s (t / s) - gaussianGramTail w δ a (c / a)| ≤ 32 * (R / b) * √d := by
  obtain ⟨hu,hv⟩ := gram_variance_steps hb ha hs hr
  rw [gaussianGramTail_covariance w δ (by linarith [neg_le_abs t] : 0 < s + t)
    (by linarith [le_abs_self t]), gaussianGramTail_covariance w δ
    (by linarith [neg_le_abs c] : 0 < a + c) (by linarith [le_abs_self c])]
  exact varianceProb_change (measurableSet_gramEvent w δ) hd hu hv

theorem gram_variance_steps_unit (hr : |a - 1| + |c| ≤ R) (hR : R ≤ 1 / 2) :
    VarianceStep 1 (a + c) (2 * R) ∧ VarianceStep 1 (a - c) (2 * R) := by
  have hh := gram_variance_steps (b := 1 / 2) (a := 1) (c := 0) (s := a) (t := c)
    (by norm_num) (by norm_num) (by linarith [neg_le_abs (a - 1)]) (by simpa using hr :
      |a - 1| + |c - 0| ≤ R)
  simpa only [add_zero, sub_zero, show R / (1 / 2) = 2 * R by ring] using hh

theorem gaussianGramTail_transport (hr : |a - 1| + |c| ≤ R) (hR : R ≤ 1 / 2)
    (hL : 1 ≤ L) :
    gaussianGramTail w δ 1 0 + exp (-L) ≤
      (gaussianGramTail w δ a (c / a) + exp (-L)) * exp (16 * R * quadraticLevel d L) := by
  obtain ⟨hu,hv⟩ := gram_variance_steps_unit hr hR
  have ha : 1 / 2 ≤ a - |c| := by linarith [neg_le_abs (a - 1)]
  rw [gaussianGramTail_independent w δ one_pos, gaussianGramTail_covariance w δ
    (by linarith [neg_le_abs c]) (by linarith [le_abs_self c]), show 16 * R = 8 * (2 * R) by ring]
  exact varianceProb_transport (measurableSet_gramEvent w δ) hu hv hL

theorem gaussianGramTail_remainder (hr : |a - 1| + |c| ≤ R) (hR : R ≤ 1 / 2)
    (hL : 1 ≤ L) :
    |gaussianGramTail w δ a (c / a) - gaussianGramTail w δ 1 0 -
      (a - 1) * deriv (fun x ↦ gaussianGramTail w δ x 0) 1| ≤
        1032 * R ^ 2 * quadraticLevel d L ^ 2 * ((gaussianGramTail w δ 1 0 + exp (-L)) *
          exp (16 * R * quadraticLevel d L)) := by
  obtain ⟨hu,hv⟩ := gram_variance_steps_unit hr hR
  have ha : 1 / 2 ≤ a - |c| := by linarith [neg_le_abs (a - 1)]
  have hh := varianceProb_remainder (measurableSet_gramEvent w δ) hu hv hL
  rw [gramEvent_score_scale, show (a + c - 1 + (a - c - 1)) / 2 = a - 1 by ring,
    show 258 * (2 * R) ^ 2 = 1032 * R ^ 2 by ring, show 8 * (2 * R) = 16 * R by ring] at hh
  rw [gaussianGramTail_independent w δ one_pos, gaussianGramTail_covariance w δ
    (by linarith [neg_le_abs c]) (by linarith [le_abs_self c])]
  exact hh

end ELU
