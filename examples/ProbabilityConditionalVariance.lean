module

import ELU.Probability.ConditionalVariance
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Conditional variance under trivial and full information

A Gaussian variable with mean 2 and variance 9 has an explicit square-integrable
law. Trivial information leaves expected conditional variance 9. Full information
leaves zero conditional-mean error. No asymptotic approximation is used.
-/

open ELU MeasureTheory ProbabilityTheory

example (c : ℝ) : (∫ x : ℝ, (x - c) ^ 2 ∂gaussianReal 2 9) =
    (∫ x : ℝ, (x - 2) ^ 2 ∂gaussianReal 2 9) + (2 - c) ^ 2 := by
  simpa [condExp_bot, integral_id_gaussianReal] using
    integral_sq_sub_eq_condexp_decomposition (gaussianReal 2 9) bot_le
      (fun x ↦ x) (memLp_id_gaussianReal 2) c

example : (∫ x : ℝ, condVar ⊥ (fun y ↦ y) (gaussianReal 2 9) x
    ∂gaussianReal 2 9) = 9 := by
  rw [integral_condVar_eq_error_sq (gaussianReal 2 9) bot_le]
  have hvar := variance_fun_id_gaussianReal (μ := 2) (v := 9)
  rw [variance_eq_integral (show AEMeasurable (fun x : ℝ ↦ x) (gaussianReal 2 9)
    from measurable_id.aemeasurable)] at hvar
  simpa [condExp_bot] using hvar

example : (∫ x : ℝ, (x - (gaussianReal 2 9)[(fun y ↦ y) |
    borel ℝ] x) ^ 2 ∂gaussianReal 2 9) = 0 := by
  have hc : (gaussianReal 2 9)[(fun y : ℝ ↦ y) | borel ℝ] = fun y ↦ y :=
    condExp_of_stronglyMeasurable le_rfl measurable_id.stronglyMeasurable
      ((memLp_id_gaussianReal (μ := 2) (v := 9) 2).integrable (by norm_num))
  simp [hc]
