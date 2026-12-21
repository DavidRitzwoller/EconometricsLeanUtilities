/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# Comparing sine integrals by characteristic functions

The translation phase has unit norm, so the bound is independent of
the spatial location.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Complex Filter
namespace ELU

variable (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The sine integral is the negative imaginary part of a rotated
characteristic function. -/
theorem integral_shifted_sin (t x : ℝ) :
    (∫ y, Real.sin (t * (x - y)) ∂μ) =
      -(exp (((-t * x : ℝ) : ℂ) * I) * charFun μ t).im := by
  let f := fun y : ℝ ↦ exp (((t * (y - x) : ℝ) : ℂ) * I)
  have hf : Integrable f μ := by
    refine (integrable_const (1 : ℝ)).mono' (by unfold f; fun_prop) ?_
    exact Eventually.of_forall fun y ↦ (norm_exp_ofReal_mul_I _).le
  have he : exp (((-t * x : ℝ) : ℂ) * I) * charFun μ t = ∫ y, f y ∂μ := by
    rw [charFun_apply_real, ← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun y ↦ ?_
    dsimp only [f]
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [he]
  have hr : (∫ y, (f y).im ∂μ) = (∫ y, f y ∂μ).im := integral_im hf
  rw [← hr, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [f]
  rw [exp_ofReal_mul_I_im, ← Real.sin_neg, show -(t * (y - x)) = t * (x - y) by ring]

/-- A uniform-in-location comparison at each frequency. -/
theorem abs_integral_shifted_sin_sub_le (t x : ℝ) :
    |(∫ y, Real.sin (t * (x - y)) ∂μ) - ∫ y, Real.sin (t * (x - y)) ∂ν| ≤
      ‖charFun μ t - charFun ν t‖ := by
  rw [integral_shifted_sin, integral_shifted_sin, neg_sub_neg, abs_sub_comm,
    ← Complex.sub_im, ← mul_sub]
  exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul])

end ELU
