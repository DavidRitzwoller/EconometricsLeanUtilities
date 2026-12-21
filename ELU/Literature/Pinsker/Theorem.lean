/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module


public import ELU.Literature.Pinsker.Statement
public import ELU.Probability.Distributions.EntropyTest
import Mathlib.Tactic.Linarith

/-!
# Pinsker's inequality by exponential testing
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace ELU

/-- Test the centered event indicator at four times the signed change
in probability. Its sub-Gaussian parameter is one quarter. -/
theorem pinsker_exponential (Ω : Type*) [MeasurableSpace Ω] : ExponentialPinsker Ω := by
  classical
  intro μ ν _ _ L hL hl he A hA
  let X : Ω → ℝ := A.indicator 1
  have hm : Measurable X := measurable_const.indicator hA
  have hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards with ω
    by_cases hw : ω ∈ A <;> simp [X, hw]
  have hs := hasSubgaussianMGF_of_mem_Icc hm.aemeasurable hb
  have hx : Integrable X ν := (integrable_const 1).indicator hA
  have ht := subgaussian_entropy_test hL hl he (hx.sub (integrable_const μ[X])) hs
    (4 * (ν.real A - μ.real A))
  simp only [Pi.sub_apply] at ht
  rw [integral_sub hx (integrable_const _), integral_const, probReal_univ, one_smul,
    show ν[X] = ν.real A from integral_indicator_one hA,
    show μ[X] = μ.real A from integral_indicator_one hA] at ht
  norm_num at ht
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  linarith only [ht]

end ELU
