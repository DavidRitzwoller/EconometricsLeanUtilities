/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Interpolation.MatchedMoments
public import ELU.Probability.FiniteSampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Separation of sample means under the matched laws

Use the two exceptional probabilities separately. The distance from
the midpoint is one quarter of the first moment gap.
-/

@[expose] public section
open MeasureTheory
namespace ELU

variable {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Finite I]
  {L r : ℕ} {μ ν : Measure I} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {x : I → ℝ}

theorem unit_draws_good (μ : Measure I) [IsProbabilityMeasure μ]
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    1 - 1 / (r * t ^ 2) ≤ (Measure.pi fun _ : Fin r ↦ μ).real
      {u | |(∑ j, x (u j)) / r - ∫ i, x i ∂μ| ≤ t} := by
  let G := {u : Fin r → I | |(∑ j, x (u j)) / r - ∫ i, x i ∂μ| ≤ t}
  have hg : MeasurableSet G := (Set.toFinite G).measurableSet
  have h2 : (∫ i, x i ^ 2 ∂μ) ≤ 1 := by
    refine (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (integrable_const (1 : ℝ))
      (.of_forall fun i ↦ pow_le_one₀ (hx i).1 (hx i).2)).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  have hu := (finite_draws_tail μ x hr ht).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h2 (by positivity)))
  have hc : (Measure.pi fun _ : Fin r ↦ μ).real Gᶜ ≤ 1 / (r * t ^ 2) := by
    have hG : Gᶜ = {u : Fin r → I | t < |(∑ j, x (u j)) / r - ∫ i, x i ∂μ|} := by
      ext u
      simp [G]
    rw [hG, measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  rw [probReal_compl_eq_one_sub hg] at hc
  exact sub_le_comm.mp hc

theorem MatchedMoments.separation (h : MatchedMoments L x μ ν) (hL : 1 ≤ L) (hr : 0 < r) :
    let z := ((∫ i, x i ∂μ) + ∫ i, x i ∂ν) / 2
    let t := 1 / (4 * (L : ℝ) ^ 2)
    let β := 16 * (L : ℝ) ^ 4 / r
    (1 - β ≤ (Measure.pi fun _ : Fin r ↦ μ).real {u | (∑ j, x (u j)) / r ≤ z - t}) ∧
    (1 - β ≤ (Measure.pi fun _ : Fin r ↦ ν).real {u | z + t ≤ (∑ j, x (u j)) / r}) := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L from hL)
  let t := 1 / (4 * (L : ℝ) ^ 2)
  have ht : 0 < t := by unfold t; positivity
  have he : 1 / (r * t ^ 2) = 16 * (L : ℝ) ^ 4 / r := by
    unfold t
    field_simp
    ring
  have hd : (∫ i, x i ∂ν) - (∫ i, x i ∂μ) = 4 * t := h.gap.trans (by unfold t; ring)
  dsimp only
  unfold t at hd
  rw [← he]
  constructor
  · refine (unit_draws_good μ h.range hr ht).trans (measureReal_mono ?_)
    intro u hu
    rw [Set.mem_ofPred_eq] at hu
    unfold t at hu
    change (∑ j, x (u j)) / r ≤ _
    linarith only [hd, (abs_le.mp hu).2]
  · refine (unit_draws_good ν h.range hr ht).trans (measureReal_mono ?_)
    intro u hu
    rw [Set.mem_ofPred_eq] at hu
    unfold t at hu
    change _ ≤ (∑ j, x (u j)) / r
    linarith only [hd, (abs_le.mp hu).1]

end ELU
