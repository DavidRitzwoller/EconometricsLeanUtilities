/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Comparison to an expectation on a high-probability event

Markov's inequality controls the mass lost by restricting to the
event. Express its proof in the same integral as the comparison.
-/

@[expose] public section
open MeasureTheory
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X R : Ω → ℝ} {a b r k p : ℝ}

/-- On the event R ≤ 2r a nonnegative statistic controls a constant.
A second moment estimate suffices to transfer this comparison to the mean. -/
theorem good_event_comparison (hx : Integrable X μ) (hr : Integrable (fun ω ↦ R ω ^ 2) μ)
    (hn : ∀ ω, 0 ≤ X ω) (ha : 0 ≤ a) (hk : 0 ≤ k) (hb : 0 ≤ b)
    (hp : (∫ ω, X ω ∂μ) ≤ p) (he : b ≤ p) (hs : 0 < r)
    (hR : (∫ ω, R ω ^ 2 ∂μ) ≤ r ^ 2) (hc : ∀ ω, R ω ≤ 2 * r → a ≤ (X ω + b) * k) :
    a ≤ 3 * p * k := by
  have hf := (hx.add (integrable_const b)).mul_const k
  have hi := hr.const_mul (a / (4 * r ^ 2))
  have ht : (∫ _ : Ω, a ∂μ) ≤
      ∫ ω, (X ω + b) * k + a / (4 * r ^ 2) * R ω ^ 2 ∂μ := by
    refine integral_mono (integrable_const _) (hf.add hi) fun ω ↦ ?_
    by_cases h : R ω ≤ 2 * r
    · exact (hc ω h).trans (le_add_of_nonneg_right (by positivity))
    refine (le_add_of_nonneg_left (mul_nonneg (add_nonneg (hn ω) hb) hk)).trans' ?_
    have ht : 4 * r ^ 2 ≤ R ω ^ 2 := by nlinarith
    exact (show a = a / (4 * r ^ 2) * (4 * r ^ 2) by field_simp).trans_le
      (mul_le_mul_of_nonneg_left ht (by positivity))
  have hf' : Integrable (fun ω ↦ (X ω + b) * k) μ := hf
  rw [integral_add hf' hi, integral_mul_const, integral_add hx (integrable_const _),
    integral_const_mul, integral_const, integral_const, probReal_univ, one_smul, one_smul] at ht
  have hu := (mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ a / (4 * r ^ 2))).trans_eq
    (show a / (4 * r ^ 2) * r ^ 2 = a / 4 by field_simp)
  have hkp := mul_le_mul_of_nonneg_right (add_le_add hp he) hk
  linarith only [ha, ht, hu, hkp]

end ELU
