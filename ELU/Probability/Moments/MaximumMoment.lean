/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Moments.MomentNorm

/-!
# Real moment norms of maxima
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
  {X Y : Ω → ℝ}

/-- A maximum has all finite moments if both inputs do. -/
theorem AllMoments.max (hx : AllMoments μ X) (hy : AllMoments μ Y) :
    AllMoments μ (fun ω ↦ max (X ω) (Y ω)) := by
  apply (hx.abs.add hy.abs).of_abs_le
  · exact hx.integrable.aestronglyMeasurable.sup hy.integrable.aestronglyMeasurable
  filter_upwards with ω
  rcases le_total (X ω) (Y ω) with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (abs_nonneg _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (abs_nonneg _)

/-- The real moment norm of a pointwise maximum is at most the sum
of the two norms. -/
theorem lpNorm_max_le (hx : MemLp X p μ) (hy : MemLp Y p μ) (hp : 1 ≤ p) :
    lpNorm (fun ω ↦ max (X ω) (Y ω)) p μ ≤ lpNorm X p μ + lpNorm Y p μ := by
  refine (lpNorm_mono_real (hx.norm.add hy.norm) ?_).trans ?_
  · intro ω
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rcases le_total (X ω) (Y ω) with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (abs_nonneg _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (abs_nonneg _)
  · simpa only [lpNorm_norm hx.aestronglyMeasurable, lpNorm_norm hy.aestronglyMeasurable]
      using lpNorm_add_le (g := fun ω ↦ ‖Y ω‖) hx.norm hp

end ELU
