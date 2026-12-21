/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Series.GeometricGap
public import ELU.Analysis.Interpolation.MatchedMoments
import Mathlib.Tactic.Ring

/-!
# Series comparison for two bounded laws with matching higher moments
-/

@[expose] public section
open MeasureTheory
namespace ELU

variable {I : Type*} [MeasurableSpace I] {L : ℕ}

noncomputable def signedMoment (x : I → ℝ) (μ₀ μ₁ : Measure I) (j : ℕ) :=
  (∫ i, x i ^ j ∂μ₁) - ∫ i, x i ^ j ∂μ₀

variable {x : I → ℝ} {μ₀ μ₁ : Measure I} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]

theorem signedMoment_bound (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) :
    |signedMoment x μ₀ μ₁ j| ≤ 1 := by
  have h (μ : Measure I) [IsProbabilityMeasure μ] : (∫ i, x i ^ j ∂μ) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg fun i ↦ pow_nonneg (hx i).1 _, ?_⟩
    simpa using integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun i ↦ pow_nonneg (hx i).1 j)
      (integrable_const (μ := μ) (1 : ℝ))
      (Filter.Eventually.of_forall fun i ↦ pow_le_one₀ (hx i).1 (hx i).2)
  rw [signedMoment, abs_le]
  obtain ⟨hl,hu⟩ := h μ₀
  obtain ⟨hl',hu'⟩ := h μ₁
  constructor <;> linarith

theorem MatchedMoments.series_bound (h : MatchedMoments L x μ₀ μ₁)
    (hL : 1 ≤ L) {a t b s r : ℝ} {c : ℕ → ℝ}
    (ht : |t| * s ≤ 1 / 2) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (ho : |c 1| ≤ b * r) (hc : ∀ j, j ≠ 1 → |c j| ≤ s ^ j * r)
    (ha : HasSum (fun j ↦ t ^ j * signedMoment x μ₀ μ₁ j * c j) a) :
    |a| ≤ (|t| / L ^ 2 * b + (1 / 2 : ℝ) ^ L) * r := by
  rw [add_mul]
  apply abs_hasSum_gap ha hL
  · simp [signedMoment]
  · simp only [pow_one, signedMoment, h.gap, abs_mul, abs_of_nonneg (show 0 ≤ 1 / (L : ℝ) ^ 2
      by positivity)]
    refine (mul_le_mul_of_nonneg_left ho (by positivity)).trans_eq ?_
    ring
  · intro j hj hjL
    rw [signedMoment, h.same _ hj hjL, sub_self, mul_zero, zero_mul]
  · intro j hj
    rw [abs_mul, abs_mul, abs_pow]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (signedMoment_bound h.range j) (by positivity))
      (hc j (by omega)) (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_one, ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht _) hr

end ELU
