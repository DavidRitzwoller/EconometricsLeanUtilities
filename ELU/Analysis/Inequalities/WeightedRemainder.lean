/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Moments.MomentNorm
import Mathlib.Tactic.Linarith

/-!
# Integrability and bounds for weighted remainders

An integrable envelope formed from the first two moments controls
both the absolute and the signed weighted error.
-/

@[expose] public section
open MeasureTheory Real
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {W R X : Ω → ℝ} {a b : ℝ}

theorem AllMoments.mul_const (h : AllMoments μ X) (a : ℝ) :
    AllMoments μ (fun ω ↦ X ω * a) :=
  fun _ hp ↦ (h _ hp).mul_const a

theorem AllMoments.div_const (h : AllMoments μ X) (a : ℝ) :
    AllMoments μ (fun ω ↦ X ω / a) := by
  simpa only [div_eq_mul_inv] using h.mul_const a⁻¹

theorem AllMoments.sqrt [IsFiniteMeasure μ] (h : AllMoments μ X) :
    AllMoments μ (fun ω ↦ Real.sqrt (X ω)) := by
  apply (h.abs.add (allMoments_const 1)).of_abs_le
  · exact h.integrable.aemeasurable.sqrt.aestronglyMeasurable
  filter_upwards with ω
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [le_abs_self (X ω), abs_nonneg (X ω), sq_nonneg |X ω|]⟩

/-- A bound on the integral of the weighted absolute remainder.
The envelope coefficients need only give the pointwise bound. -/
theorem weighted_remainder_le [IsFiniteMeasure μ] (hw : AllMoments μ W)
    (hr : AllMoments μ R) (hb : ∀ ω, |X ω| ≤ a * R ω + b * R ω ^ 2) :
    (∫ ω, |W ω| * |X ω| ∂μ) ≤ a * (∫ ω, |W ω| * R ω ∂μ) +
      b * (∫ ω, |W ω| * R ω ^ 2 ∂μ) := by
  have h1 := (hw.abs.mul hr).const_mul a
  have h2 := (hw.abs.mul (hr.pow 2)).const_mul b
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1.integrable h2.integrable]
  apply integral_mono_of_nonneg (.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (h1.add h2).integrable
  filter_upwards with ω
  simpa only [mul_add, mul_left_comm] using mul_le_mul_of_nonneg_left (hb ω) (abs_nonneg (W ω))

/-- Transfer an absolute estimate to a signed weighted expectation. -/
theorem abs_integral_mul_le_abs (μ : Measure Ω) (W X : Ω → ℝ) :
    |∫ ω, W ω * X ω ∂μ| ≤ ∫ ω, |W ω| * |X ω| ∂μ := by
  simpa only [Real.norm_eq_abs, abs_mul] using norm_integral_le_integral_norm
    (μ := μ) (fun ω ↦ W ω * X ω)

end ELU
