/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Decision.LabelPrior
public import ELU.Analysis.Interpolation.MatchedSeparation
public import ELU.Statistics.Decision.TwoPriorRisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Two priors for an affine function of the empirical mean

Additional independent labels and an auxiliary parameter need not
be observed. The likelihood can depend on all three coordinates.
-/

@[expose] public section
open MeasureTheory Finset
namespace ELU

variable {S E Ω Y : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]
  [MeasurableSpace E] [Fintype E] [Nonempty E] [MeasurableSpace Ω] [MeasurableSpace Y]
  {s L : ℕ} {x : S → ℝ} {μ₀ μ₁ : Measure S} [IsProbabilityMeasure μ₀]
  [IsProbabilityMeasure μ₁] {A B α p : ℝ}

theorem MatchedMoments.label_lower (h : MatchedMoments L x μ₀ μ₁)
    (hL : 1 ≤ L) (hs : 0 < s) (ν : Measure Ω) [IsProbabilityMeasure ν]
    {P : LabelPoint (Fin s) S E Ω → Measure Y} [∀ q, IsProbabilityMeasure (P q)]
    {F : LabelPoint (Fin s) S E Ω → ℝ}
    (hm : ∀ U, MeasurableSet U → Measurable (fun q ↦ (P q).real U))
    (hA : 0 < A) (hB : 0 < B)
    (hF : ∀ q, F q = A + B * ((∑ j, x (q.1.1 j)) / s))
    (htv : ∀ U, MeasurableSet U →
      |(∫ q, (P q).real U ∂labelPrior (Fin s) E μ₁ ν) -
        ∫ q, (P q).real U ∂labelPrior (Fin s) E μ₀ ν| ≤ α)
    (hp : 0 ≤ p) (he : p < (1 - α - 16 * (L : ℝ) ^ 4 / s - 16 * L ^ 4 / s) / 2) :
    ENNReal.ofReal (B * (1 / (4 * (L : ℝ) ^ 2)) * √p / (A + B)) ≤ minimaxRMSE P F := by
  have := labelPrior_probability μ₀ ν (Fin s) E
  have := labelPrior_probability μ₁ ν (Fin s) E
  let z := ((∫ i, x i ∂μ₀) + ∫ i, x i ∂μ₁) / 2
  let t := 1 / (4 * (L : ℝ) ^ 2)
  have ht : 0 < t := by
    have : 0 < L := hL
    unfold t
    positivity
  have hf : Measurable F := by
    rw [funext hF]
    exact (measurable_of_finite (fun u : Fin s → S ↦ A + B * ((∑ j, x (u j)) / s))).comp
      (measurable_fst.comp measurable_fst)
  have hb : ∀ q, 0 < F q ∧ F q ≤ A + B := by
    intro q
    rw [hF]
    have h₀ : 0 ≤ ∑ j, x (q.1.1 j) := sum_nonneg fun j _ ↦ (h.range _).1
    have h₁ : ∑ j, x (q.1.1 j) ≤ (s : ℝ) := by
      simpa using sum_le_sum (s := univ) (fun (j : Fin s) _ ↦ (h.range (q.1.1 j)).2)
    exact ⟨by positivity, add_le_add_right
      (mul_le_of_le_one_right hB.le (div_le_one_of_le₀ h₁ (by positivity))) _⟩
  obtain ⟨h₀, h₁⟩ := h.separation hL hs
  refine minimaxRMSE_twoPrior (ζ := A + B * z) hm hf hb (mul_pos hB ht) ?_ ?_ htv hp he
  · rw [← (labelPrior_draws μ₀ ν (Fin s) E).measureReal_preimage
      (Set.toFinite _).measurableSet.nullMeasurableSet] at h₀
    refine h₀.trans (measureReal_mono ?_)
    intro q hq
    change (∑ j, x (q.1.1 j)) / s ≤ z - t at hq
    change F q ≤ A + B * z - B * t
    rw [hF, add_sub_assoc, ← mul_sub]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hq hB.le) _
  · rw [← (labelPrior_draws μ₁ ν (Fin s) E).measureReal_preimage
      (Set.toFinite _).measurableSet.nullMeasurableSet] at h₁
    refine h₁.trans (measureReal_mono ?_)
    intro q hq
    change z + t ≤ (∑ j, x (q.1.1 j)) / s at hq
    change A + B * z + B * t ≤ F q
    rw [hF, add_assoc, ← mul_add]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hq hB.le) _

/-- A uniform version when the slope does not exceed the intercept. -/
theorem MatchedMoments.label_relative (h : MatchedMoments L x μ₀ μ₁)
    (hL : 1 ≤ L) (hs : 0 < s) (ν : Measure Ω) [IsProbabilityMeasure ν]
    {P : LabelPoint (Fin s) S E Ω → Measure Y} [∀ q, IsProbabilityMeasure (P q)]
    {F : LabelPoint (Fin s) S E Ω → ℝ}
    (hm : ∀ U, MeasurableSet U → Measurable (fun q ↦ (P q).real U))
    (hA : 0 < A) (hB : 0 < B) (hBA : B ≤ A)
    (hF : ∀ q, F q = A + B * ((∑ j, x (q.1.1 j)) / s))
    (htv : ∀ U, MeasurableSet U →
      |(∫ q, (P q).real U ∂labelPrior (Fin s) E μ₁ ν) -
        ∫ q, (P q).real U ∂labelPrior (Fin s) E μ₀ ν| ≤ α)
    (ha : α ≤ 1 / 4) (hb : 16 * (L : ℝ) ^ 4 / s ≤ 1 / 8) :
    ENNReal.ofReal ((B / A) / (32 * (L : ℝ) ^ 2)) ≤ minimaxRMSE P F := by
  have h₁ := h.label_lower (p := 1 / 16) hL hs ν hm hA hB hF htv (by norm_num)
    (by linarith only [ha, hb])
  have hx : √(1 / 16 : ℝ) = 1 / 4 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  rw [hx] at h₁
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h₁
  have : 0 < L := hL
  calc
    _ = B * (1 / (4 * (L : ℝ) ^ 2)) * (1 / 4) / (A + A) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add_right hBA _)

end ELU
