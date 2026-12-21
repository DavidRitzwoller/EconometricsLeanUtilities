/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Moments.MomentNorm
public import Mathlib.Probability.CondVar
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing standard deviations through conditional means

The comparison variable need not be independent of the conditioning
information. Only its unconditional variance is needed.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace ELU

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ}

theorem lpNorm_two_eq_sqrt_integral (hX : AEStronglyMeasurable X μ) :
    lpNorm X 2 μ = √(∫ ω, X ω ^ 2 ∂μ) := by
  have he := lpNorm_even_pow hX (by decide : 0 < 1)
  simp only [Nat.cast_one, mul_one] at he
  rw [← he, sqrt_sq lpNorm_nonneg]

variable [IsProbabilityMeasure μ]

theorem sqrt_variance_comparison (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    √(Var[X; μ]) ≤ √(Var[Y; μ]) + lpNorm (X - Y) 2 μ := by
  let Z (ω : Ω) := Y ω - μ[Y]
  have hz : MemLp Z 2 μ := hY.sub (memLp_const _)
  have ht := lpNorm_add_le (g := X - Y) hz one_le_two
  have he : Z + (X - Y) = (fun ω ↦ X ω - μ[Y]) := by
    funext ω
    simp only [Z, Pi.add_apply, Pi.sub_apply]
    ring
  have hx : MemLp (fun ω ↦ X ω - μ[Y]) 2 μ := hX.sub (memLp_const _)
  rw [he, lpNorm_two_eq_sqrt_integral hx.aestronglyMeasurable,
    lpNorm_two_eq_sqrt_integral hz.aestronglyMeasurable] at ht
  rw [variance_eq_integral hY.aemeasurable]
  refine le_trans (sqrt_le_sqrt ?_) ht
  rw [← variance_sub_const hX.aestronglyMeasurable μ[Y]]
  exact variance_le_expectation_sq hx.aestronglyMeasurable

theorem mean_condVar_nonneg (hm : m ≤ m₀) (X : Ω → ℝ) :
    0 ≤ μ[Var[X; μ | m]] := by
  rw [condVar, integral_condExp hm]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Apply total variance to both variables and compare their
conditional expectations in the second moment norm. -/
theorem sqrt_variance_components (hm : m ≤ m₀) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    √(Var[X; μ]) ≤ √(Var[Y; μ]) + lpNorm (μ[X | m] - μ[Y | m]) 2 μ +
      √(μ[Var[X; μ | m]]) := by
  have he := integral_condVar_add_variance_condExp hm hY
  have h0 := mean_condVar_nonneg (μ := μ) hm Y
  have hy : Var[μ[Y | m]; μ] ≤ Var[Y; μ] := by linarith
  have hs := sqrt_variance_comparison (hX.condExp (m := m) one_le_two)
    (hY.condExp (m := m) one_le_two)
  rw [← integral_condVar_add_variance_condExp hm hX]
  refine le_trans ?_ (add_le_add_left (hs.trans (add_le_add_left (sqrt_le_sqrt hy) _)) _)
  apply (sqrt_le_left (by positivity)).mpr
  nlinarith [sq_sqrt (mean_condVar_nonneg (μ := μ) hm X),
    sq_sqrt (variance_nonneg (μ[X | m]) μ),
    mul_nonneg (sqrt_nonneg μ[Var[X; μ | m]]) (sqrt_nonneg (Var[μ[X | m]; μ]))]

end ELU
