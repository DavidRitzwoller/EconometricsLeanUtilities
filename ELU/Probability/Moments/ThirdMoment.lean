/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second and third moments on a probability space

An elementary supporting-line argument gives the exact comparison
between the root mean square and the third absolute moment.
-/

@[expose] public section
open MeasureTheory Real Finset
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The third absolute moment dominates the cube of the root mean square. -/
theorem sqrt_second_cube_le_third {X : Ω → ℝ} (h : MemLp X 3 μ) :
    (√(∫ ω, X ω ^ 2 ∂μ)) ^ 3 ≤ ∫ ω, |X ω| ^ 3 ∂μ := by
  let u := √(∫ ω, X ω ^ 2 ∂μ)
  have hu : 0 ≤ u := sqrt_nonneg _
  have hs : u ^ 2 = ∫ ω, X ω ^ 2 ∂μ := sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have h2 := (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp
    (h.mono_exponent (by norm_num))
  have h3 : Integrable (fun ω ↦ |X ω| ^ 3) μ := by
    simp only [← Real.norm_eq_abs]
    exact MemLp.integrable_norm_pow' (p := 3) (by simpa using h)
  have ht := integral_mono (h2.const_mul (3 * u))
    ((h3.const_mul 2).add (integrable_const (u ^ 3))) (by
      intro ω
      change 3 * u * X ω ^ 2 ≤ 2 * |X ω| ^ 3 + u ^ 3
      rw [← sq_abs (X ω)]
      nlinarith only [mul_nonneg (sq_nonneg (|X ω| - u))
        (show 0 ≤ 2 * |X ω| + u by positivity)])
  rw [integral_add' (h3.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul, ← hs] at ht
  change u ^ 3 ≤ _
  linarith only [ht]

/-- A row of positive total second moment has strictly positive total
third absolute moment, even if some summands vanish. -/
theorem sum_third_pos [Fintype I] {X : I → Ω → ℝ} (h : ∀ i, MemLp (X i) 3 μ)
    (hv : 0 < ∑ i, ∫ ω, X i ω ^ 2 ∂μ) : 0 < ∑ i, ∫ ω, |X i ω| ^ 3 ∂μ := by
  have hex : ∃ i, 0 < ∫ ω, X i ω ^ 2 ∂μ := by
    by_contra! he
    exact hv.not_ge (sum_nonpos fun i _ ↦ he i)
  obtain ⟨i, hp⟩ := hex
  exact sum_pos' (fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
    ⟨i, mem_univ i, (pow_pos (sqrt_pos.mpr hp) 3).trans_le (sqrt_second_cube_le_third (h i))⟩

end ELU
