/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Selection.MatrixChoice
import Mathlib.Tactic.Linarith

/-!
# Variance and squared error of a randomly chosen Gaussian quadratic form
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
  {A : Ω → Matrix I I ℝ} {M : Matrix I I ℝ} {X : Ω → I → ℝ}

/-- Conditional quadratic variance and the variance of the conditional mean. -/
theorem MatrixChoice.variance_decomposition (ha : MatrixChoice A)
    (h : GaussianVector μ X M) (hm : M.PosSemidef) (hi : IndepFun X A μ) :
    Var[fun ω ↦ quadraticValue (A ω) (X ω); μ] =
      Var[fun ω ↦ (A ω * M).trace; μ] + ∫ ω, quadraticVariance (A ω) M ∂μ := by
  have := h.joint.isProbabilityMeasure
  have ht := ha.moments (μ := μ) (fun a ↦ (a * M).trace) 2 (by simp)
  have hv := (ha.moments (μ := μ) (fun a ↦ quadraticVariance a M)).integrable
  have hx := ha.quadratic_moments h 2 (by simp)
  have he := ha.quadratic_second h hm hi
  rw [integral_add ht.integrable_sq hv] at he
  rw [variance_eq_sub hx, variance_eq_sub ht, ha.quadratic_mean h hm hi]
  simp only [Pi.pow_apply]
  linarith only [he]

variable {Z : Ω → ℝ}

/-- Exact bias-variance decomposition about any deterministic target. -/
theorem square_about_target [IsProbabilityMeasure μ] (hz : MemLp Z 2 μ) (t : ℝ) :
    (∫ ω, (Z ω - t) ^ 2 ∂μ) = Var[Z; μ] + (μ[Z] - t) ^ 2 := by
  have he := variance_eq_sub (hz.sub (memLp_const t))
  rw [integral_sub' (hz.integrable one_le_two) (integrable_const _), integral_const,
    probReal_univ, one_smul] at he
  change Var[fun ω ↦ Z ω - t; μ] = (∫ ω, (Z ω - t) ^ 2 ∂μ) - (μ[Z] - t) ^ 2 at he
  rw [variance_sub_const hz.aestronglyMeasurable] at he
  exact (eq_sub_iff_add_eq.mp he).symm

end ELU
