/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Inequalities.WeightedRemainder

/-!
# Weighted expectations under an affine envelope
-/

@[expose] public section
open MeasureTheory
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {W R X : Ω → ℝ} {a b : ℝ}

theorem weighted_affine_le (hw : AllMoments μ W) (hr : AllMoments μ R)
    (hb : ∀ ω, |X ω| ≤ a + b * R ω) :
    (∫ ω, |W ω| * |X ω| ∂μ) ≤ a * (∫ ω, |W ω| ∂μ) +
      b * (∫ ω, |W ω| * R ω ∂μ) := by
  have h1 := hw.abs.const_mul a
  have h2 := (hw.abs.mul hr).const_mul b
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1.integrable h2.integrable]
  apply integral_mono_of_nonneg (.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (h1.add h2).integrable
  filter_upwards with ω
  simpa only [mul_add, mul_comm (|W ω|) a, mul_left_comm] using
    mul_le_mul_of_nonneg_left (hb ω) (abs_nonneg (W ω))

end ELU
