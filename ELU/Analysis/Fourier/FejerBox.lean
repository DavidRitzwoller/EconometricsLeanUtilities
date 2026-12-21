/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Fourier.FejerLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximation from inside an open symmetric interval

The cutoff is T². Shrinking each boundary by 1/T before smoothing
selects the open interval even when there are atoms at its endpoints.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace ELU

noncomputable def fejerCell (a T x : ℝ) : ℝ :=
  cdf fejerLaw (T ^ 2 * (a - x) - T) - cdf fejerLaw (T ^ 2 * (-a - x) + T)

theorem measurable_fejerCell (a T : ℝ) : Measurable (fejerCell a T) :=
  ((monotone_cdf fejerLaw).measurable.comp (show Measurable fun x ↦ T ^ 2 * (a - x) - T by
    fun_prop)).sub ((monotone_cdf fejerLaw).measurable.comp
      (show Measurable fun x ↦ T ^ 2 * (-a - x) + T by fun_prop))

theorem abs_fejerCell_le (a T x : ℝ) : |fejerCell a T x| ≤ 1 :=
  abs_sub_le_iff.mpr ⟨(sub_le_self _ (cdf_nonneg _ _)).trans (cdf_le_one _ _),
    (sub_le_self _ (cdf_nonneg _ _)).trans (cdf_le_one _ _)⟩

theorem quadratic_cutoff_pos {u : ℝ} (hu : 0 < u) :
    Tendsto (fun T : ℝ ↦ T ^ 2 * u - T) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (2 / u), eventually_ge_atTop 0] with t h ht
  change t ≤ t ^ 2 * u - t
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hu).mp h) ht]

theorem quadratic_cutoff_neg {u : ℝ} (hu : u ≤ 0) :
    Tendsto (fun T : ℝ ↦ T ^ 2 * u - T) atTop atBot := by
  refine tendsto_atBot_mono (fun T ↦ ?_) tendsto_neg_atTop_atBot
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg T) hu]

theorem tendsto_fejerCell {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Tendsto (fun T ↦ fejerCell a T x) atTop (𝓝 (if |x| < a then 1 else 0)) := by
  have h1 := tendsto_cdf_atTop fejerLaw
  have h2 := tendsto_cdf_atBot fejerLaw
  have h3 : (fun T : ℝ ↦ T ^ 2 * (-a - x) + T) =
      fun T ↦ -(T ^ 2 * (a + x) - T) := by ext; ring
  unfold fejerCell
  simp_rw [show ∀ T : ℝ, T ^ 2 * (-a - x) + T = -(T ^ 2 * (a + x) - T)
    from congrFun h3]
  by_cases hp : |x| < a
  · rw [ite_eq_left hp]
    obtain ⟨hl,hu⟩ := abs_lt.mp hp
    simpa only [Function.comp_def, sub_zero] using
      (h1.comp (quadratic_cutoff_pos (sub_pos.mpr hu))).sub
        (h2.comp (tendsto_neg_atTop_atBot.comp
          (quadratic_cutoff_pos (show 0 < a + x by linarith))))
  rw [ite_eq_right hp]
  rcases le_or_gt x (-a) with h | h
  · simpa only [Function.comp_def, sub_self] using
      (h1.comp (quadratic_cutoff_pos (show 0 < a - x by linarith))).sub
        (h1.comp (tendsto_neg_atBot_atTop.comp
          (quadratic_cutoff_neg (show a + x ≤ 0 by linarith))))
  have h4 : a ≤ x := le_of_not_gt fun hx ↦ hp (abs_lt.mpr ⟨h,hx⟩)
  simpa only [Function.comp_def, sub_self] using
    (h2.comp (quadratic_cutoff_neg (sub_nonpos.mpr h4))).sub
      (h2.comp (tendsto_neg_atTop_atBot.comp
        (quadratic_cutoff_pos (show 0 < a + x by linarith))))

end ELU
