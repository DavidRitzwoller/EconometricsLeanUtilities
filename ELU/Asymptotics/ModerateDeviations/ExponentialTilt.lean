/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Moments.Tilted
import Mathlib.Tactic.Linarith

/-!
# Exponential tilting and log moment generating functions

The tilted cumulant generating function is a difference of two original
cumulant generating functions. On events with a bounded likelihood ratio
one can turn a lower bound on tilted mass into one on original mass.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {t u : ℝ}

/-- Integrability of an exponential under a tilt is the integrability
at the sum of the two parameters. -/
theorem integrable_exp_tilted_iff (ht : Integrable (fun ω ↦ exp (t * X ω)) μ) :
    Integrable (fun ω ↦ exp (u * X ω)) (μ.tilted (fun ω ↦ t * X ω)) ↔
      Integrable (fun ω ↦ exp ((t + u) * X ω)) μ := by
  rw [integrable_tilted_iff (f := fun ω ↦ t * X ω) ht]
  simp only [add_mul, exp_add, smul_eq_mul]

/-- Shift formula for the cumulant generating function under a tilt. -/
theorem cgf_tilted_eq [IsProbabilityMeasure μ] (ht : Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hu : Integrable (fun ω ↦ exp ((t + u) * X ω)) μ) :
    cgf X (μ.tilted (fun ω ↦ t * X ω)) u = cgf X μ (t + u) - cgf X μ t := by
  have he : mgf X (μ.tilted (fun ω ↦ t * X ω)) u = mgf X μ (t + u) / mgf X μ t := by
    unfold mgf
    rw [integral_exp_tilted (fun ω ↦ t * X ω) (fun ω ↦ u * X ω)]
    simp only [Pi.add_apply, add_mul]
  rw [cgf, he, log_div (mgf_pos hu).ne' (mgf_pos ht).ne']
  rfl

/-- An upper bound on the likelihood ratio over an event bounds the tilted mass. -/
theorem tilted_mass_le [IsProbabilityMeasure μ] (ht : Integrable (fun ω ↦ exp (t * X ω)) μ)
    {s : Set Ω} (hs : MeasurableSet s) {b : ℝ} (hb : ∀ ω ∈ s, t * X ω ≤ b) :
    (μ.tilted (fun ω ↦ t * X ω)).real s ≤ μ.real s * exp (b - cgf X μ t) := by
  have hi : Integrable (fun ω ↦ exp (t * X ω - cgf X μ t)) μ := by
    simp only [exp_sub]
    exact ht.div_const _
  rw [measureReal_def, tilted_mul_apply_eq_ofReal_integral_cgf s ht,
    ENNReal.toReal_ofReal (integral_nonneg (fun _ ↦ (exp_pos _).le))]
  calc
    _ ≤ ∫ _ in s, exp (b - cgf X μ t) ∂μ :=
      setIntegral_mono_on hi.integrableOn (integrableOn_const (measure_ne_top _ _)) hs
        (fun ω hω ↦ exp_le_exp.mpr (sub_le_sub_right (hb ω hω) _))
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

/-- A positive mass under the tilted law gives a logarithmic lower bound
on the original mass of any larger event. -/
theorem log_mass_ge_of_tilt [IsProbabilityMeasure μ]
    (ht : Integrable (fun ω ↦ exp (t * X ω)) μ)
    {s S : Set Ω} (hs : MeasurableSet s) (hS : s ⊆ S) {b : ℝ}
    (hb : ∀ ω ∈ s, t * X ω ≤ b) {c : ℝ} (hc : 0 < c)
    (hm : c ≤ (μ.tilted (fun ω ↦ t * X ω)).real s) :
    0 < μ.real S ∧ cgf X μ t - b + log c ≤ log (μ.real S) := by
  have he := (hm.trans (tilted_mass_le ht hs hb)).trans
    (mul_le_mul_of_nonneg_right (measureReal_mono hS) (exp_pos _).le)
  have hp := pos_of_mul_pos_left (hc.trans_le he) (exp_pos _).le
  have hl := log_le_log hc he
  rw [log_mul hp.ne' (exp_pos _).ne', log_exp] at hl
  exact ⟨hp, by linarith⟩

end ELU
