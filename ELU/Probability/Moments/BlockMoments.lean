/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Moments.BlockClipping
public import ELU.Analysis.Series.WeightedShiftedExp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Moment growth for blocks of clipped increments
-/

@[expose] public section
open MeasureTheory Real
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Ω → ℝ} {X : Ω → I → ℝ} {B K : ℝ}

theorem integral_abs_le_lpNorm_two (h : MemLp W 2 μ) :
    (∫ ω, |W ω| ∂μ) ≤ lpNorm W 2 μ := by
  simpa using weighted_power_le h (allMoments_const (1 : ℝ)) (q := 1) one_pos

/-- The bound uses only the unclipped marginal moment norms and the
second moment norm of the common weight. -/
theorem weighted_block_moments [Fintype I] [Nonempty I] (hw : AllMoments μ W)
    (hb : lpNorm W 2 μ ≤ B) (hx : ∀ i, AllMoments μ (fun ω ↦ X ω i))
    (hk : ∀ i (m : ℕ), 0 < m → lpNorm (fun ω ↦ X ω i) (2 * m) μ ≤ K * m)
    (r : ℝ) (m : ℕ) :
    (∫ ω, |W ω| * (finiteAbsMax (fun i ↦ clipIncrement r (X ω i))) ^ m ∂μ) ≤
      Fintype.card I * B * (K * m) ^ m := by
  rw [mul_assoc]
  refine weighted_finiteAbsMax hw.abs (fun ω ↦ abs_nonneg _)
    (X := fun ω i ↦ clipIncrement r (X ω i)) (fun i ↦ (hx i).clip r) m (fun i ↦ ?_)
  rcases eq_or_ne m 0 with h | h
  · subst m
    simpa only [pow_zero, mul_one] using
      (integral_abs_le_lpNorm_two (hw 2 (by simp))).trans hb
  have hm := Nat.pos_of_ne_zero h
  refine (weighted_power_le (hw 2 (by simp)) ((hx i).clip r) hm).trans ?_
  have hc : lpNorm (fun ω ↦ clipIncrement r (X ω i)) (2 * m) μ ≤ K * m := by
    refine le_trans ?_ (hk i m hm)
    have ht := lpNorm_mono_real ((hx i).abs (2 * m) (ENNReal.mul_ne_top (by simp) (by simp)))
      (f := fun ω ↦ clipIncrement r (X ω i)) fun ω ↦ abs_clipIncrement r (X ω i)
    simpa only [← norm_eq_abs, lpNorm_norm (hx i).integrable.aestronglyMeasurable] using ht
  exact mul_le_mul hb (pow_le_pow_left₀ lpNorm_nonneg hc _) (pow_nonneg lpNorm_nonneg _)
    (lpNorm_nonneg.trans hb)

end ELU
