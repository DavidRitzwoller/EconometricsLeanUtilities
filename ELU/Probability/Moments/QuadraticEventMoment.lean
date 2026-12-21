/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Moments.LocalQuadraticMGF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First and second moments restricted to a rare event

Truncate at the sum of the Gaussian and exponential tail scales.
An exponential majorant integrates the remaining tail. The free
logarithmic level also permits an event of probability zero.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℝ} {d : ℕ} {L : ℝ}

/-- The sum of the two scales at log level L. -/
noncomputable def quadraticLevel (d : ℕ) (L : ℝ) : ℝ := √(d * L) + L

theorem quadraticLevel_pos (d : ℕ) (hL : 0 < L) : 0 < quadraticLevel d L :=
  add_pos_of_nonneg_of_pos (sqrt_nonneg _) hL

theorem quadraticLevel_sq (d : ℕ) (hL : 0 ≤ L) :
    d * L ≤ quadraticLevel d L ^ 2 ∧ quadraticLevel d L ^ 2 ≤ 2 * (d * L + L ^ 2) := by
  unfold quadraticLevel
  have he := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg d) hL)
  constructor
  · nlinarith [mul_nonneg (Real.sqrt_nonneg (d * L)) hL]
  · nlinarith [sq_nonneg (√(d * L) - L)]

/-- Choose the tilt to give a cumulant bound at most L. -/
theorem quadraticLevel_tilt (d : ℕ) (hL : 0 < L) :
    let t := L / (4 * quadraticLevel d L)
    0 < t ∧ t ≤ 1 / 4 ∧ 4 * d * t ^ 2 ≤ L := by
  have hp := quadraticLevel_pos d hL
  have he : L ≤ quadraticLevel d L := le_add_of_nonneg_left (sqrt_nonneg _)
  dsimp only
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith), ?_⟩
  have hh := (quadraticLevel_sq d hL.le).1
  field_simp
  nlinarith [sq_nonneg (quadraticLevel d L)]

theorem square_cutoff_exp {x T : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ T) :
    x ^ 2 ≤ 2 * T ^ 2 + 4 * exp (x - T) := by
  rcases le_total x T with h | h
  · nlinarith [Real.exp_pos (x - T)]
  have he := Real.pow_div_factorial_le_exp (x - T) (sub_nonneg.mpr h) 2
  norm_num at he
  nlinarith [sq_nonneg (x - 2 * T)]

/-- Integral of the exponential tail envelope. -/
theorem LocalQuadraticMGF.shifted_exp (h : LocalQuadraticMGF μ X d)
    (hL : 0 < L) (A : Set Ω) :
    let t := L / (4 * quadraticLevel d L)
    Integrable (fun ω ↦ exp (t * |X ω| - 2 * L)) μ ∧
      (∫ ω in A, exp (t * |X ω| - 2 * L) ∂μ) ≤ 2 * exp (-L) := by
  intro t
  obtain ⟨hp, ht, hu⟩ := quadraticLevel_tilt d hL
  obtain ⟨hi, he⟩ := h.abs_exp (t := t) (by rw [abs_of_pos hp]; exact ht)
  simp_rw [Real.exp_sub]
  refine ⟨hi.div_const _, (setIntegral_le_integral (hi.div_const _)
    (.of_forall fun _ ↦ by dsimp; positivity)).trans ?_⟩
  rw [integral_div, div_le_iff₀ (exp_pos _), mul_assoc, ← exp_add]
  exact he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num))

/-- Truncated first absolute moment with a free log level. -/
theorem LocalQuadraticMGF.event_first [IsFiniteMeasure μ]
    (h : LocalQuadraticMGF μ X d) (hL : 1 ≤ L) (A : Set Ω) :
    (∫ ω in A, |X ω| ∂μ) ≤ 8 * quadraticLevel d L * (μ.real A + exp (-L)) := by
  have hl : 0 < L := by linarith
  let r := quadraticLevel d L
  let t := L / (4 * r)
  have hr : 0 < r := quadraticLevel_pos d hl
  have ht : 0 < t := (quadraticLevel_tilt d hl).1
  obtain ⟨hi, he⟩ := h.shifted_exp hl A
  have hh : (∫ ω in A, t * |X ω| ∂μ) ≤
      ∫ ω in A, 2 * L + exp (t * |X ω| - 2 * L) ∂μ := by
    apply integral_mono_of_nonneg (.of_forall fun _ ↦ mul_nonneg ht.le (abs_nonneg _))
      ((integrable_const (2 * L)).add hi.integrableOn)
    exact .of_forall fun ω ↦ by
      dsimp
      linarith only [Real.add_one_le_exp (t * |X ω| - 2 * L)]
  rw [integral_const_mul, integral_add (integrable_const _) hi.integrableOn, setIntegral_const,
    smul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ ht
  have ht' : t * (8 * r * (μ.real A + exp (-L))) =
      2 * L * (μ.real A + exp (-L)) := by unfold t; field_simp; ring
  rw [ht']
  nlinarith only [hh, he, mul_le_mul_of_nonneg_right hL (exp_pos (-L)).le]

/-- Truncated second moment at the same log level. -/
theorem LocalQuadraticMGF.event_second [IsFiniteMeasure μ]
    (h : LocalQuadraticMGF μ X d) (hL : 1 ≤ L) (A : Set Ω) :
    (∫ ω in A, X ω ^ 2 ∂μ) ≤ 128 * quadraticLevel d L ^ 2 * (μ.real A + exp (-L)) := by
  have hl : 0 < L := by linarith
  let r := quadraticLevel d L
  let t := L / (4 * r)
  have hr : 0 < r := quadraticLevel_pos d hl
  have ht : 0 < t := (quadraticLevel_tilt d hl).1
  obtain ⟨hi, he⟩ := h.shifted_exp hl A
  have hh : (∫ ω in A, t ^ 2 * X ω ^ 2 ∂μ) ≤
      ∫ ω in A, 2 * (2 * L) ^ 2 + 4 * exp (t * |X ω| - 2 * L) ∂μ := by
    apply integral_mono_of_nonneg (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ((integrable_const (2 * (2 * L) ^ 2)).add (hi.integrableOn.const_mul 4))
    exact .of_forall fun ω ↦ by
      simpa only [Pi.add_apply, mul_pow t, sq_abs] using
        square_cutoff_exp (mul_nonneg ht.le (abs_nonneg (X ω))) (by positivity : 0 ≤ 2 * L)
  rw [integral_const_mul, integral_add (integrable_const _) (hi.integrableOn.const_mul 4),
    setIntegral_const, integral_const_mul, smul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  have ht' : t ^ 2 * (128 * r ^ 2 * (μ.real A + exp (-L))) =
      8 * L ^ 2 * (μ.real A + exp (-L)) := by unfold t; field_simp; ring
  rw [ht']
  have h1 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  nlinarith only [hh, he, mul_le_mul_of_nonneg_right h1 (exp_pos (-L)).le]

end ELU
