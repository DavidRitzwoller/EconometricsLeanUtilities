/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
No license is granted for this project.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.ConditionalExpectation
public import Mathlib.Probability.CondVar
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

import Mathlib.Tactic.Ring

/-!
# Conditional column-mean variance decompositions

The orthogonal decomposition is valid for any conditioning sub-sigma-algebra.
It supplies the within/between column identity in the interpretation denominator.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ELU

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The conditional-mean error is orthogonal to the conditional mean minus any constant. -/
theorem integral_condexp_error_mul (hm : m ≤ mΩ) (X : Ω → ℝ)
    (hX : MemLp X 2 μ) (c : ℝ) :
    ∫ ω, (X ω - μ[X | m] ω) * (μ[X | m] ω - c) ∂μ = 0 := by
  have hM : MemLp (μ[X | m]) 2 μ := hX.condExp one_le_two
  have hR : MemLp (fun ω ↦ X ω - μ[X | m] ω) 2 μ := hX.sub hM
  have hC : MemLp (fun ω ↦ μ[X | m] ω - c) 2 μ := hM.sub (memLp_const c)
  have hp := condExp_mul_of_stronglyMeasurable_right
    (stronglyMeasurable_condExp.sub stronglyMeasurable_const)
    (hR.integrable_mul hC) (hR.integrable one_le_two)
  have hz := condexp_sub_condexp (μ := μ) hm X (hX.integrable one_le_two)
  have he : μ[(fun ω ↦ (X ω - μ[X | m] ω) * (μ[X | m] ω - c)) | m] =ᵐ[μ]
      fun _ ↦ 0 := by
    filter_upwards [hp, hz] with ω hp hz
    simpa only [Pi.mul_apply, hz, zero_mul] using! hp
  rw [← integral_condExp hm, integral_congr_ae he]
  simp

/-- Squared deviation from a fixed reference splits into conditional residual
energy and conditional-mean deviation, without a cross term. -/
theorem integral_sq_sub_eq_condexp_decomposition (hm : m ≤ mΩ)
    (X : Ω → ℝ) (hX : MemLp X 2 μ) (c : ℝ) :
    (∫ ω, (X ω - c) ^ 2 ∂μ) =
      (∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ) +
      ∫ ω, (μ[X | m] ω - c) ^ 2 ∂μ := by
  have hM : MemLp (μ[X | m]) 2 μ := hX.condExp one_le_two
  have hR : MemLp (fun ω ↦ X ω - μ[X | m] ω) 2 μ := hX.sub hM
  have hC : MemLp (fun ω ↦ μ[X | m] ω - c) 2 μ := hM.sub (memLp_const c)
  have he (ω : Ω) : (X ω - c) ^ 2 =
      (X ω - μ[X | m] ω) ^ 2 + (μ[X | m] ω - c) ^ 2 +
        2 * ((X ω - μ[X | m] ω) * (μ[X | m] ω - c)) := by ring
  simp_rw [he]
  erw [integral_add (hR.integrable_sq.add hC.integrable_sq)
    ((hR.integrable_mul hC).const_mul 2),
    integral_add hR.integrable_sq hC.integrable_sq, integral_const_mul,
    integral_condexp_error_mul μ hm X hX c]
  ring

/-- Expected conditional variance equals expected squared conditional-mean error. -/
theorem integral_condVar_eq_error_sq (hm : m ≤ mΩ) (X : Ω → ℝ) :
    (∫ ω, condVar m X μ ω ∂μ) = ∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ := by
  simpa only [condVar, Pi.pow_apply, Pi.sub_apply] using!
    (integral_condExp (μ := μ) (f := (X - μ[X | m]) ^ 2) hm)

end ELU
