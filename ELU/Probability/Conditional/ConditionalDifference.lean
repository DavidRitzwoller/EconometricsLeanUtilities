/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Conditional.VarianceComponents
public import ELU.Probability.Conditional.ConditionalPairVariance
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second moments and conditional covariances of differences
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
namespace ELU

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y Z W : Ω → ℝ}

/-- Split a mean square into the squared norm of the conditional mean
and the expected conditional variance. -/
theorem integral_sq_sub_conditional (hm : m ≤ m₀) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    (∫ ω, (X ω - Y ω) ^ 2 ∂μ) = lpNorm (μ[X | m] - μ[Y | m]) 2 μ ^ 2 +
      μ[Var[X - Y; μ | m]] := by
  have hu := hx.sub hy
  have ht := integral_condVar_add_variance_condExp hm hu
  rw [variance_eq_sub (hu.condExp one_le_two), variance_eq_sub hu,
    integral_condExp hm] at ht
  have hv := (hx.condExp (m := m) one_le_two).sub (hy.condExp (m := m) one_le_two)
  have he := lpNorm_even_pow hv.aestronglyMeasurable (by decide : 0 < 1)
  simp only [Nat.cast_one, mul_one] at he
  have hs := condExp_sub (hx.integrable one_le_two) (hy.integrable one_le_two) m
  have hi : μ[μ[X - Y | m] ^ 2] = ∫ ω, (μ[X | m] - μ[Y | m]) ω ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hs] with ω h
    simp only [Pi.pow_apply, h]
  rw [he, ← hi]
  change μ[(X - Y) ^ 2] = _
  linarith only [ht]

/-- Combine four conditional product formulas before taking expectations. -/
theorem conditional_covariance_difference (m : MeasurableSpace Ω)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (hz : MemLp Z 2 μ) (hw : MemLp W 2 μ) :
    μ[(X - Y) * (Z - W) | m] - μ[X - Y | m] * μ[Z - W | m] =ᵐ[μ]
      (μ[X * Z | m] - μ[X | m] * μ[Z | m]) - (μ[X * W | m] - μ[X | m] * μ[W | m]) -
      ((μ[Y * Z | m] - μ[Y | m] * μ[Z | m]) - (μ[Y * W | m] - μ[Y | m] * μ[W | m])) := by
  rw [sub_mul, mul_sub, mul_sub]
  have he := condExp_sub ((hx.integrable_mul hz).sub (hx.integrable_mul hw))
    ((hy.integrable_mul hz).sub (hy.integrable_mul hw)) m
  filter_upwards [he, condExp_sub (hx.integrable_mul hz) (hx.integrable_mul hw) m,
    condExp_sub (hy.integrable_mul hz) (hy.integrable_mul hw) m,
    condExp_sub (hx.integrable one_le_two) (hy.integrable one_le_two) m,
    condExp_sub (hz.integrable one_le_two) (hw.integrable one_le_two) m]
    with ω h h1 h2 h3 h4
  simp only [Pi.sub_apply, Pi.mul_apply, h, h1, h2, h3, h4]
  ring

end ELU
