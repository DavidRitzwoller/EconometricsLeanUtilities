/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A second moment lower bound

A quadratic majorant of the identity yields the half-threshold
Paley–Zygmund bound. The formulation accepts a lower bound on the mean.
-/

@[expose] public section
open MeasureTheory
namespace ELU

/-- Probability of exceeding half a positive lower bound on the expectation. -/
theorem half_mean_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hm : Measurable X) (hx : MemLp X 2 μ)
    {a : ℝ} (ha : 0 < a) (he : a ≤ ∫ w, X w ∂μ) {C : ℝ} (hc : 0 < C)
    (hb : (∫ w, X w ^ 2 ∂μ) ≤ C * a / 2) :
    a / (2 * C) ≤ μ.real {w | a / 2 < X w} := by
  let s := {w | a / 2 < X w}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hm
  have hi := (integrable_const (μ := μ) (C ^ 2)).indicator hs
  have h := integral_mono (((hx.integrable one_le_two).const_mul (2*C)).sub
    (integrable_const (C*a))) (hx.integrable_sq.add hi)
    (show (fun w ↦ 2*C * X w) - (fun _ ↦ C*a) ≤
      (fun w ↦ X w ^ 2) + s.indicator (fun _ ↦ C ^ 2) from by
        intro w
        simp only [Pi.sub_apply,Pi.add_apply]
        by_cases hw : w ∈ s
        · rw [Set.indicator_of_mem hw]
          nlinarith [sq_nonneg (X w - C)]
        rw [Set.indicator_of_notMem hw]
        have h' : X w ≤ a / 2 := le_of_not_gt hw
        nlinarith [mul_le_mul_of_nonneg_left h' hc.le,sq_nonneg (X w)])
  rw [integral_sub' ((hx.integrable one_le_two).const_mul _) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul,
    integral_add' hx.integrable_sq hi,integral_indicator hs,setIntegral_const,smul_eq_mul] at h
  change a / (2*C) ≤ μ.real s
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hc
  linarith only [h,hb,mul_le_mul_of_nonneg_left he hc.le]

end ELU
