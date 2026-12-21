/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Selection.SelectionRows
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A lower tail for the total count and an upper tail for row counts
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Finset Filter
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {n s : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Fin n → Fin n → Set Ω}
  {A : Ω → Matrix (Fin n) (Fin n) ℝ} {p ε : ℝ}

/-- A lower count with high probability when the sparse exception fraction
is small compared with the common inclusion probability. -/
theorem SelectionMatrix.count_tail (ha : SelectionMatrix A U)
    (a : Fin n → Fin n → ℝ) (hs : ∀ i, #{k | k ≠ i ∧ a i k ≠ 0} ≤ s)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hz : ∀ i j, a i j = 0 → μ.real (U i j) = p)
    (hc : ∀ i j k l, a i k = 0 → a i l = 0 → a j k = 0 → a j l = 0 →
      eventCov μ (U i j) (U k l) = 0)
    (hn : 0 < n) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hr : (s : ℝ) + 1 ≤ n * (ε * p / 256)) :
    μ.real {ω | selectionCount (A ω) < (n : ℝ) ^ 2 * p / 2} ≤ ε / 2 := by
  have h1 := ha.count_bias a hs ⟨hp.1.le,hp.2⟩ hz
  have h2 := ha.count_variance a hs hc
  rw [Fintype.card_fin] at h1 h2
  let m := ∫ ω, selectionCount (A ω) ∂μ
  have h0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp' := hp.1
  have he := hε.1
  have hb : |m - (n : ℝ) ^ 2 * p| ≤ (n : ℝ) ^ 2 * p / 4 := by
    refine h1.trans ((mul_le_mul_of_nonneg_left hr h0.le).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_right hε.2 (by positivity : 0 ≤ (n : ℝ) ^ 2 * p)]
  have hv : Var[fun ω ↦ selectionCount (A ω); μ] ≤ ε / 2 * ((n : ℝ) ^ 2 * p / 4) ^ 2 := by
    refine h2.trans ?_
    calc
      _ ≤ 4 * ((s : ℝ) + 1) * n * (2 * (n : ℝ) ^ 2 * p) :=
        mul_le_mul_of_nonneg_left (show m ≤ _ by
          nlinarith [(abs_le.mp hb).2, mul_pos (sq_pos_of_pos h0) hp']) (by positivity)
      _ ≤ 4 * (n * (ε * p / 256)) * n * (2 * (n : ℝ) ^ 2 * p) := by gcongr
      _ = _ := by ring
  have ht := meas_ge_le_variance_div_sq (ha.count_lp (μ := μ))
    (by positivity : 0 < (n : ℝ) ^ 2 * p / 4)
  refine le_trans (measureReal_mono ?_) ((ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans ?_)
  · intro ω hω
    change selectionCount (A ω) < _ at hω
    change _ ≤ |selectionCount (A ω) - m|
    linarith [(abs_le.mp hb).1, neg_le_abs (selectionCount (A ω) - m)]
  · rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))]
    exact (div_le_iff₀ (by positivity)).mpr hv

/-- An upper bound for the centering loss from joint inclusions in one row. -/
theorem SelectionMatrix.rows_tail (ha : SelectionMatrix A U)
    (a : Fin n → Fin n → ℝ) (hs : ∀ i, #{k | k ≠ i ∧ a i k ≠ 0} ≤ s)
    (hn : 0 < n) (hp : 0 < p) (hε : 0 < ε)
    (hr : (s : ℝ) + 1 ≤ n * (ε * p / 256))
    (hj : ∀ i j k, a i j = 0 → a i k = 0 → a j k = 0 →
      μ.real (U i j ∩ U i k) ≤ ε * p / 32) :
    μ.real {ω | (n : ℝ) ^ 3 * p / 8 < rowSquareSum (A ω)} ≤ ε / 2 := by
  have hb := ha.rows_bound a hs (by positivity) hj
  rw [Fintype.card_fin] at hb
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ sum_nonneg (fun i _ ↦ sq_nonneg (∑ j, A ω i j)))
    (ha.rows_integrable (μ := μ)) ((n : ℝ) ^ 3 * p / 8)
  refine le_trans (measureReal_mono (fun ω (h : _ < rowSquareSum (A ω)) ↦ h.le))
    (le_of_mul_le_mul_left (hm.trans (hb.trans ?_)) (by positivity))
  have he := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (n : ℝ) ^ 2)
  linarith [show 0 ≤ (n : ℝ) ^ 3 * ε * p by positivity]

end ELU
