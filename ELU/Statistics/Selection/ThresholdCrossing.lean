/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absolute threshold decisions under simultaneous perturbations
-/

@[expose] public section
open MeasureTheory Set
open scoped symmDiff
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X Y Z : Ω → ℝ} {δ a b w q α ε : ℝ}

/-- Cover a disagreement by a boundary band and the event of a large
change. Both the threshold and the variable may move. -/
theorem threshold_disagreement (μ : Measure Ω) [IsFiniteMeasure μ]
    (X Y : Ω → ℝ) (δ a w : ℝ) :
    μ.real ({ω | δ ≤ |X ω|} ∆ {ω | a ≤ |Y ω|}) ≤
      μ.real {ω | |(|X ω| - δ)| ≤ w} + μ.real {ω | w < |Y ω - X ω| + |a - δ|} := by
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro ω ho
  apply or_iff_not_imp_right.mpr
  intro he
  have hl := le_of_not_gt (show ¬ w < |Y ω - X ω| + |a - δ| from he)
  have hr := abs_le.mp (abs_abs_sub_abs_le_abs_sub (Y ω) (X ω))
  have hd := abs_le.mp (le_refl |a - δ|)
  change |(|X ω| - δ)| ≤ w
  rw [abs_le]
  rcases ho with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · change δ ≤ |X ω| at h1
    change ¬ a ≤ |Y ω| at h2
    constructor <;> linarith [abs_nonneg (a - δ), abs_nonneg (Y ω - X ω)]
  · change a ≤ |Y ω| at h1
    change ¬ δ ≤ |X ω| at h2
    constructor <;> linarith [abs_nonneg (a - δ), abs_nonneg (Y ω - X ω)]

/-- Compare two screens through a common reference. The final relative
estimate uses the tail of the second screen, so no lower bound on the
reference probability is needed. -/
theorem relative_threshold_crossing (ha : 0 ≤ α) (ha' : α ≤ 1 / 4) (he : 0 ≤ ε)
    (hY : μ.real {ω | w < |Y ω - X ω| + |a - δ|} ≤ ε)
    (hZ : μ.real {ω | w < |Z ω - X ω| + |b - δ|} ≤ ε)
    (hX : μ.real {ω | |(|X ω| - δ)| ≤ w} ≤
      2 * min q (α * μ.real {ω | δ ≤ |X ω|} + (1 + α⁻¹) * q ^ 2) + ε) :
    μ.real ({ω | a ≤ |Y ω|} ∆ {ω | b ≤ |Z ω|}) ≤
      min (4 * q + 4 * ε)
        (8 * α * μ.real {ω | b ≤ |Z ω|} + 8 * (1 + α⁻¹) * q ^ 2 + 8 * ε) := by
  let T := {ω | δ ≤ |X ω|}
  let A := {ω | a ≤ |Y ω|}
  let B := {ω | b ≤ |Z ω|}
  let U := {ω | |(|X ω| - δ)| ≤ w}
  have hy : μ.real (T ∆ A) ≤ μ.real U + ε :=
    (threshold_disagreement μ X Y δ a w).trans (add_le_add le_rfl hY)
  have hz : μ.real (T ∆ B) ≤ μ.real U + ε :=
    (threshold_disagreement μ X Z δ b w).trans (add_le_add le_rfl hZ)
  have ht : μ.real T ≤ μ.real B + μ.real (T ∆ B) := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω h
    exact or_iff_not_imp_left.mpr fun hh ↦ Or.inl ⟨h,hh⟩
  have hu : μ.real (A ∆ B) ≤ (μ.real U + ε) + (μ.real U + ε) := by
    rw [symmDiff_comm T A] at hy
    exact (measureReal_symmDiff_le (μ := μ) (s := A) (t := T) B).trans (add_le_add hy hz)
  apply hu.trans
  refine le_min ?_ ?_
  · have hm : μ.real U ≤ 2 * q + ε := hX.trans (by gcongr; exact min_le_left _ _)
    linarith only [hm]
  have hm : μ.real U ≤ 2 * (α * μ.real T + (1 + α⁻¹) * q ^ 2) + ε :=
    hX.trans (by gcongr; exact min_le_right _ _)
  have hf := mul_le_mul_of_nonneg_left ht ha
  have hg := mul_le_mul_of_nonneg_left hz ha
  have hh := mul_le_mul_of_nonneg_right ha' (add_nonneg (measureReal_nonneg (μ := μ)
    (s := U)) he)
  linarith only [hm,hf,hg,hh,he]

end ELU
