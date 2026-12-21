/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The real-line Fejér kernel

Work with the unnormalized squared sinc function. Its total mass is
strictly positive and finite. Its triangular cosine representation
uses only the frequencies from zero to one.
-/

@[expose] public section
open MeasureTheory Real Set
namespace ELU

/-- Unnormalized Fejér kernel with frequency cutoff one. -/
noncomputable def fejer (x : ℝ) : ℝ := sinc (x / 2) ^ 2 / 2

theorem fejer_nonneg (x : ℝ) : 0 ≤ fejer x := by unfold fejer; positivity

theorem continuous_fejer : Continuous fejer :=
  ((continuous_sinc.comp (continuous_id.div_const 2)).pow 2).div_const 2

theorem fejer_eq {x : ℝ} (hx : x ≠ 0) : fejer x = (1 - cos x) / x ^ 2 := by
  have he := Real.cos_two_mul_eq_one_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at he
  unfold fejer
  rw [sinc_of_ne_zero (by exact div_ne_zero hx (by norm_num)), he]
  field_simp
  ring

/-- Compare with the integrable Cauchy envelope on the whole line. -/
theorem integrable_fejer : Integrable fejer := by
  refine (integrable_inv_one_add_sq.const_mul 3).mono'
    continuous_fejer.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (fejer_nonneg _), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hb : fejer x ≤ 1 / 2 := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_one (x / 2)) 2
    rw [sq_abs, one_pow] at hs
    unfold fejer
    linarith
  have ht : fejer x * x ^ 2 ≤ 2 := by
    by_cases hx : x = 0
    · simp [hx]
    rw [fejer_eq hx, div_mul_cancel₀ _ (pow_ne_zero _ hx)]
    linarith [Real.neg_one_le_cos x]
  linarith

theorem integral_fejer_pos : 0 < ∫ x, fejer x :=
  integral_pos_of_integrable_nonneg_ne_zero (x := 0) continuous_fejer integrable_fejer
    fejer_nonneg (by norm_num [fejer])

/-- Triangular cosine formula on the bounded positive frequency interval. -/
theorem fejer_cosine (x : ℝ) :
    (∫ u in Ioc (0 : ℝ) 1, (1 - u) * cos (u * x)) = fejer x := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  by_cases hx : x = 0
  · simp only [hx, mul_zero, Real.cos_zero, mul_one]
    rw [intervalIntegral.integral_sub (intervalIntegrable_const)
      (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
    norm_num [fejer]
  let F := fun u : ℝ ↦ (1 - u) * sin (u * x) / x - cos (u * x) / x ^ 2
  have hd (u : ℝ) : HasDerivAt F ((1 - u) * cos (u * x)) u := by
    have h := (hasDerivAt_id' u).mul_const x
    convert (((((hasDerivAt_id' u).const_sub 1).mul h.sin).div_const x).sub
      (h.cos.div_const (x ^ 2))) using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
    (by exact (show Continuous (fun u ↦ (1 - u) * cos (u * x)) by fun_prop).intervalIntegrable _ _)]
  simp only [F, sub_self, zero_mul, zero_div, one_mul, Real.sin_zero, Real.cos_zero,
    mul_zero, fejer_eq hx]
  ring

end ELU
