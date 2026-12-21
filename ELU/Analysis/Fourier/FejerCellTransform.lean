/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Fourier.FejerBox
public import ELU.Analysis.Fourier.FejerComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cosine representation of the symmetric interval approximation
-/

@[expose] public section
open MeasureTheory Real Set Filter
namespace ELU

noncomputable def fejerWeight (a T u : ℝ) :=
  2 * fejerWave (T ^ 2 * a - T) u / fejerMass

theorem measurable_fejerWeight (a T : ℝ) : Measurable (fejerWeight a T) := by
  unfold fejerWeight fejerWave
  fun_prop

theorem fejerCell_integral (a T x : ℝ) :
    fejerCell a T x =
      ∫ u in Ioc (0 : ℝ) 1, fejerWeight a T u * cos (T ^ 2 * u * x) := by
  have h (u : ℝ) :
      fejerWeight a T u * cos (T ^ 2 * u * x) =
      (fejerWave (T ^ 2 * (a - x) - T) u - fejerWave (T ^ 2 * (-a - x) + T) u) /
        fejerMass := by
    simp only [fejerWeight, fejerWave]
    rw [show u * (T ^ 2 * (a - x) - T) = u * (T ^ 2 * a - T) - T ^ 2 * u * x by ring,
      show u * (T ^ 2 * (-a - x) + T) = -(u * (T ^ 2 * a - T) + T ^ 2 * u * x) by ring,
      sin_neg, sin_sub, sin_add]
    ring
  simp_rw [h]
  rw [integral_div, integral_sub (integrable_fejerWave _) (integrable_fejerWave _),
    fejerCell, fejerLaw_cdf_add, fejerLaw_cdf_add (T ^ 2 * (-a - x) + T)]
  unfold fejerPrimitive
  ring

theorem abs_fejerWeight {a T u : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ T) (hu : u ∈ Ioc (0 : ℝ) 1) :
    |fejerWeight a T u| ≤ (2 * (a + 1) / fejerMass) * T ^ 2 := by
  have h0 := zero_le_one.trans ht
  have h1 : |T ^ 2 * a - T| ≤ (a + 1) * T ^ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ T ^ 2 * a), abs_of_nonneg h0]
    nlinarith
  rw [fejerWeight, abs_div, abs_mul, abs_of_pos fejerMass_pos,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((fejerWave_le _ hu).trans h1) (by norm_num))
      fejerMass_pos.le).trans_eq ?_
  ring

end ELU
