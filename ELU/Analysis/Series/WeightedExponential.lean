/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Series.NonnegativeSeries
public import ELU.Analysis.Inequalities.WeightedRemainder
public import ELU.Analysis.Series.MomentSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential integrability from weighted moment growth

The weight and the perturbation need not be independent. The same
series argument controls the two extra powers in a Taylor remainder.
-/

@[expose] public section
open MeasureTheory Real
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {W R : Ω → ℝ} {A B K t : ℝ}

theorem integral_weighted_exp (hw : AllMoments μ W) (hr : AllMoments μ R)
    (hn : ∀ ω, 0 ≤ W ω) (hp : ∀ ω, 0 ≤ R ω) (ht : 0 ≤ t)
    (hb : ∀ n : ℕ, t ^ n / n.factorial * (∫ ω, W ω * R ω ^ n ∂μ) ≤ A * (1 / 2) ^ n) :
    Integrable (fun ω ↦ W ω * exp (t * R ω)) μ ∧
      (∫ ω, W ω * exp (t * R ω) ∂μ) ≤ 2 * A := by
  let F (n : ℕ) (ω : Ω) := t ^ n / n.factorial * (W ω * R ω ^ n)
  have hi (n : ℕ) : Integrable (F n) μ := ((hw.mul (hr.pow n)).const_mul _).integrable
  have hF (n : ℕ) (ω : Ω) : 0 ≤ F n ω := by
    have := hn ω
    have := hp ω
    unfold F
    positivity
  refine integral_geometric_series_le hi hF (fun n ↦ ?_) (fun ω ↦ ?_)
    (hw.integrable.aemeasurable.mul
      (hr.const_mul t).integrable.aemeasurable.exp).aestronglyMeasurable
  · unfold F
    rw [integral_const_mul]
    exact hb n
  · have he : HasSum (fun n : ℕ ↦ (t * R ω) ^ n / n.factorial) (exp (t * R ω)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    have hh (n : ℕ) : F n ω = W ω * ((t * R ω) ^ n / n.factorial) := by
      unfold F
      rw [mul_pow]
      ring
    simp_rw [hh]
    exact he.mul_left _

theorem weighted_quadratic_moment (hw : AllMoments μ W) (hr : AllMoments μ R) (v : ℝ) (n : ℕ) :
    (∫ ω, W ω * (v ^ 2 + R ω ^ 2) * R ω ^ n ∂μ) =
      v ^ 2 * (∫ ω, W ω * R ω ^ n ∂μ) + ∫ ω, W ω * R ω ^ (n + 2) ∂μ := by
  rw [← integral_const_mul, ← integral_add ((hw.mul (hr.pow n)).const_mul _).integrable
    (hw.mul (hr.pow _)).integrable]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [pow_add]
  ring

/-- Bound the weighted quadratic remainder with an exponential factor. -/
theorem weighted_exponential_remainder (hw : AllMoments μ W) (hr : AllMoments μ R)
    (hn : ∀ ω, 0 ≤ W ω) (hp : ∀ ω, 0 ≤ R ω) (hB : 0 ≤ B) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hs : 4 * exp 1 * K * t ≤ 1 / 2) (v : ℝ)
    (hm : ∀ n : ℕ, (∫ ω, W ω * R ω ^ n ∂μ) ≤ B * (K * n) ^ n) :
    Integrable (fun ω ↦ W ω * (v ^ 2 + R ω ^ 2) * exp (t * R ω)) μ ∧
      (∫ ω, W ω * (v ^ 2 + R ω ^ 2) * exp (t * R ω) ∂μ) ≤
        2 * (v ^ 2 * B + 4 * exp 2 * B * K ^ 2) := by
  refine integral_weighted_exp (hw.mul ((allMoments_const (v ^ 2)).add (hr.pow 2))) hr
    (fun ω ↦ mul_nonneg (hn ω) (by positivity)) hp ht (fun n ↦ ?_)
  rw [weighted_quadratic_moment hw hr, add_mul, mul_add, mul_left_comm _ (v ^ 2), mul_assoc (v ^ 2)]
  have ht' : 0 ≤ t ^ n / n.factorial := by positivity
  refine add_le_add (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (hm n) ht').trans (moment_series_term hB hK ht hs n)) (sq_nonneg _)) ?_
  have he := hm (n + 2)
  rw [Nat.cast_add, Nat.cast_ofNat] at he
  exact (mul_le_mul_of_nonneg_left he ht').trans (moment_series_term_two hB hK ht hs n)

end ELU
