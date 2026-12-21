/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Series.WeightedExponential
public import ELU.Analysis.Series.FourthSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Squared quadratic remainders under exponential weights
-/

@[expose] public section
open MeasureTheory Real
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {W R : Ω → ℝ} {B K t : ℝ}

theorem weighted_fourth_moment (hw : AllMoments μ W) (hr : AllMoments μ R) (v : ℝ) (n : ℕ) :
    (∫ ω, W ω * (v ^ 4 + R ω ^ 4) * R ω ^ n ∂μ) =
      v ^ 4 * (∫ ω, W ω * R ω ^ n ∂μ) + ∫ ω, W ω * R ω ^ (n + 4) ∂μ := by
  rw [← integral_const_mul, ← integral_add ((hw.mul (hr.pow n)).const_mul _).integrable
    (hw.mul (hr.pow _)).integrable]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [pow_add]
  ring

theorem weighted_exponential_fourth (hw : AllMoments μ W) (hr : AllMoments μ R)
    (hn : ∀ ω, 0 ≤ W ω) (hp : ∀ ω, 0 ≤ R ω) (hB : 0 ≤ B) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hs : 16 * exp 1 * K * t ≤ 1 / 2) (v : ℝ)
    (hm : ∀ n : ℕ, (∫ ω, W ω * R ω ^ n ∂μ) ≤ B * (K * n) ^ n) :
    Integrable (fun ω ↦ W ω * (v ^ 4 + R ω ^ 4) * exp (t * R ω)) μ ∧
      (∫ ω, W ω * (v ^ 4 + R ω ^ 4) * exp (t * R ω) ∂μ) ≤
        2 * (v ^ 4 * B + 256 * exp 4 * B * K ^ 4) := by
  refine integral_weighted_exp (hw.mul ((allMoments_const (v ^ 4)).add (hr.pow 4))) hr
    (fun ω ↦ mul_nonneg (hn ω) (by positivity)) hp ht (fun n ↦ ?_)
  rw [weighted_fourth_moment hw hr, add_mul, mul_add, mul_left_comm _ (v ^ 4), mul_assoc (v ^ 4)]
  have ht' : 0 ≤ t ^ n / n.factorial := by positivity
  have hs' : 4 * exp 1 * K * t ≤ 1 / 2 := by
    linarith [show 0 ≤ exp 1 * K * t by positivity]
  refine add_le_add (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (hm n) ht').trans (moment_series_term hB hK ht hs' n)) (by positivity)) ?_
  have he := hm (n + 4)
  rw [Nat.cast_add, Nat.cast_ofNat] at he
  exact (mul_le_mul_of_nonneg_left he ht').trans (moment_series_term_four hB hK ht hs n)

/-- Avoid a mixed term by bounding the squared sum by twice the sum of squares. -/
theorem weighted_exponential_square (hw : AllMoments μ W) (hr : AllMoments μ R)
    (hn : ∀ ω, 0 ≤ W ω) (hp : ∀ ω, 0 ≤ R ω) (hB : 0 ≤ B) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hs : 16 * exp 1 * K * t ≤ 1 / 2) (v : ℝ)
    (hm : ∀ n : ℕ, (∫ ω, W ω * R ω ^ n ∂μ) ≤ B * (K * n) ^ n) :
    Integrable (fun ω ↦ W ω * (v ^ 2 + R ω ^ 2) ^ 2 * exp (t * R ω)) μ ∧
      (∫ ω, W ω * (v ^ 2 + R ω ^ 2) ^ 2 * exp (t * R ω) ∂μ) ≤
        4 * (v ^ 4 * B + 256 * exp 4 * B * K ^ 4) := by
  obtain ⟨hi,he⟩ := weighted_exponential_fourth hw hr hn hp hB hK ht hs v hm
  have hh (ω : Ω) : W ω * (v ^ 2 + R ω ^ 2) ^ 2 * exp (t * R ω) ≤
      2 * (W ω * (v ^ 4 + R ω ^ 4) * exp (t * R ω)) := by
    have hd : (v ^ 2 + R ω ^ 2) ^ 2 ≤ 2 * (v ^ 4 + R ω ^ 4) := by
      nlinarith [sq_nonneg (v ^ 2 - R ω ^ 2)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (hn ω))
      (exp_pos _).le).trans_eq (by ring)
  have h0 (ω : Ω) : 0 ≤ W ω * (v ^ 2 + R ω ^ 2) ^ 2 * exp (t * R ω) :=
    mul_nonneg (mul_nonneg (hn ω) (sq_nonneg _)) (exp_pos _).le
  have ha := (hw.mul (((allMoments_const (v ^ 2)).add (hr.pow 2)).pow 2)).integrable
  have hj := (hi.const_mul (2 : ℝ)).mono'
    (ha.aemeasurable.mul (hr.const_mul t).integrable.aemeasurable.exp).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [norm_eq_abs, Pi.mul_apply, abs_of_nonneg (h0 ω)]
      exact hh ω)
  refine ⟨hj,(integral_mono hj (hi.const_mul (2 : ℝ)) hh).trans ?_⟩
  rw [integral_const_mul]
  linarith only [he]

end ELU
