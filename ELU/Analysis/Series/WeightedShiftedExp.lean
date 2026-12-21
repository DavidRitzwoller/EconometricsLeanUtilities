/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Series.WeightedExponential
public import ELU.Analysis.Series.ShiftedMomentSeries

/-!
# Exponentially weighted powers of a perturbation
-/

@[expose] public section
open MeasureTheory Real
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {W R : Ω → ℝ} {B K t : ℝ}

/-- Shift the weighted moment sequence by any fixed order, including zero. -/
theorem weighted_shifted_exp (hw : AllMoments μ W) (hr : AllMoments μ R)
    (hn : ∀ ω, 0 ≤ W ω) (hp : ∀ ω, 0 ≤ R ω) (hB : 0 ≤ B) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (q : ℕ) (hs : 2 ^ q * exp 1 * K * t ≤ 1 / 2)
    (hm : ∀ n : ℕ, (∫ ω, W ω * R ω ^ n ∂μ) ≤ B * (K * n) ^ n) :
    Integrable (fun ω ↦ W ω * R ω ^ q * exp (t * R ω)) μ ∧
      (∫ ω, W ω * R ω ^ q * exp (t * R ω) ∂μ) ≤
        2 * (((q : ℝ) + 1) ^ q * exp q * B * K ^ q) := by
  refine integral_weighted_exp (hw.mul (hr.pow q)) hr
    (fun ω ↦ mul_nonneg (hn ω) (pow_nonneg (hp ω) _)) hp ht fun n ↦ ?_
  have hb := hm (n + q)
  rw [Nat.cast_add] at hb
  refine le_trans ?_ (moment_series_term_shift hB hK ht q hs n)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [mul_assoc, ← pow_add, Nat.add_comm q n]
  exact hb

end ELU
