/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Third absolute moments of real products and differences
-/

@[expose] public section
open MeasureTheory Real
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

/-- Cauchy–Schwarz applied to the cubes of two real random variables. -/
theorem product_third_le_sixth (hx : MemLp (fun ω ↦ X ω ^ 3) 2 μ)
    (hy : MemLp (fun ω ↦ Y ω ^ 3) 2 μ) :
    (∫ ω, |X ω * Y ω| ^ 3 ∂μ) ≤
      √(∫ ω, X ω ^ 6 ∂μ) * √(∫ ω, Y ω ^ 6 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := fun ω ↦ X ω ^ 3)
    (g := fun ω ↦ Y ω ^ 3) Real.HolderConjugate.two_two (by simpa using hx)
      (by simpa using hy)
  simp only [norm_eq_abs, rpow_two, sq_abs, ← pow_mul, ← sqrt_eq_rpow] at h
  simp only [← abs_mul, ← mul_pow, ← pow_abs] at h
  exact h

/-- The difference inequality with the optimal common coefficient. -/
theorem abs_sub_cube_le (x y : ℝ) : |x - y| ^ 3 ≤ 4 * (|x| ^ 3 + |y| ^ 3) := by
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sub x y) 3).trans ?_
  linarith only [mul_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg y))
    (sq_nonneg (|x| - |y|))]

/-- Bound the third absolute moment after subtracting a constant. -/
theorem integral_sub_cube_le [IsProbabilityMeasure μ] (hx : MemLp X 3 μ) (c : ℝ) :
    (∫ ω, |X ω - c| ^ 3 ∂μ) ≤ 4 * ((∫ ω, |X ω| ^ 3 ∂μ) + |c| ^ 3) := by
  have hi {Z : Ω → ℝ} (hz : MemLp Z 3 μ) : Integrable (fun ω ↦ |Z ω| ^ 3) μ := by
    simp only [← Real.norm_eq_abs]
    exact MemLp.integrable_norm_pow' (p := 3) (by simpa using hz)
  have he := integral_mono (hi (Z := fun ω ↦ X ω - c) (hx.sub (memLp_const c)))
    (((hi hx).add (integrable_const (|c| ^ 3))).const_mul 4) (fun ω ↦ abs_sub_cube_le (X ω) c)
  rw [integral_const_mul, integral_add' (hi hx) (integrable_const _), integral_const,
    probReal_univ, one_smul] at he
  exact he

end ELU
