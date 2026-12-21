/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Fourier.FejerKernel
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A primitive of the real-line Fejér kernel

The sine representation of the primitive only uses positive frequencies
at most one. The quotient is bounded by the absolute value of the
spatial argument. This bound permits exchanging the frequency integral
with expectation under a first moment assumption.
-/

@[expose] public section
open MeasureTheory Real Filter Set
open scoped Topology
namespace ELU

/-- The triangular weight multiplied by the integrated cosine. -/
noncomputable def fejerWave (x u : ℝ) := (1 - u) * sin (u * x) / u

/-- An odd primitive of the unnormalized kernel. -/
noncomputable def fejerPrimitive (x : ℝ) := ∫ u in Ioc (0 : ℝ) 1, fejerWave x u

theorem fejerWave_le (x : ℝ) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    |fejerWave x u| ≤ |x| := by
  have h1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have h0 := hu.1
  rw [fejerWave, abs_div, abs_mul, abs_of_nonneg h1, abs_of_pos h0, div_le_iff₀ h0]
  calc
    _ ≤ |sin (u * x)| := mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    _ ≤ |u * x| := Real.abs_sin_le_abs
    _ = _ := by rw [abs_mul, abs_of_pos h0, mul_comm]

theorem integrable_fejerWave (x : ℝ) : IntegrableOn (fejerWave x) (Ioc 0 1) := by
  have hm : Measurable (fejerWave x) := by unfold fejerWave; fun_prop
  refine (integrable_const |x|).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_eq_abs]
  exact fejerWave_le x hu

/-- Differentiate on the bounded frequency interval, using the constant
one as an integrable majorant of the derivative. -/
theorem hasDerivAt_fejerPrimitive (x : ℝ) : HasDerivAt fejerPrimitive (fejer x) x := by
  rw [← fejer_cosine]
  let D := fun y u : ℝ ↦ (1 - u) * cos (u * y)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (0 : ℝ) 1)) (s := univ) (x₀ := x)
    (F := fejerWave) (F' := D) (bound := fun _ ↦ 1) univ_mem
    (Eventually.of_forall fun y ↦ (integrable_fejerWave y).aestronglyMeasurable)
    (integrable_fejerWave x) (by unfold D; fun_prop) ?_ (integrable_const _) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu y _
    unfold D
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hu.1.le)).trans
      (Real.abs_cos_le_one _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu y _
    have h := (((hasDerivAt_id' y).const_mul u).sin.const_mul (1 - u)).div_const u
    have hp := hu.1
    unfold fejerWave D
    convert h using 1
    field_simp

/-- Identify the increment of the cumulative integral without evaluating
the normalizing constant. -/
theorem integral_fejer_Iic_sub (x : ℝ) :
    (∫ y in Iic x, fejer y) - (∫ y in Iic 0, fejer y) = fejerPrimitive x := by
  rw [intervalIntegral.integral_Iic_sub_Iic integrable_fejer.integrableOn
    integrable_fejer.integrableOn,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hasDerivAt_fejerPrimitive y)
      (continuous_fejer.intervalIntegrable _ _)]
  have h0 : fejerPrimitive 0 = 0 := by simp [fejerPrimitive, fejerWave]
  rw [h0, sub_zero]

end ELU
