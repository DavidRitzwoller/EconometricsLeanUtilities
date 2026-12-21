/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Moments.LocalQuadraticMGF
public import ELU.Probability.Moments.MomentNorm
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Derivatives of weighted exponential tilts

Use a common square-integrable exponential bound near the zero tilt.
The weight may depend on either statistic.
-/

@[expose] public section
open MeasureTheory Real Filter Set
open scoped Topology
namespace ELU

theorem exponential_tilt_bound {a b c e A B : ℝ} (ha : |a| ≤ 1 / 16) (hb : |b| ≤ 1 / 16)
    (hc : |c| ≤ A) (he : |e| ≤ B) (x y w : ℝ) :
    |exp (a * x + b * y) * (c * x + e * y) * w| ≤
      exp ((|x| + |y|) / 16) * ((A * |x| + B * |y|) * |w|) := by
  have h1 : a * x ≤ 1 / 16 * |x| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg _))
  have h2 : b * y ≤ 1 / 16 * |y| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  have h3 : |c * x + e * y| ≤ A * |x| + B * |y| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
      (mul_le_mul_of_nonneg_right he (abs_nonneg _))
  rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), mul_assoc]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [h1, h2]))
    (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)) (by positivity) (exp_pos _).le

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y W : Ω → ℝ} {d : ℕ}
  {a b c e : ℝ → ℝ} {x : ℝ}

/-- Differentiate an unnormalized two-statistic expectation when both
coefficients vanish. The local bounds on the coefficient derivatives
follow from their continuity at the evaluation point. -/
theorem hasDerivAt_tilt_integral (hx : LocalQuadraticMGF μ X d)
    (hy : LocalQuadraticMGF μ Y d) (hw : AllMoments μ W)
    (ha : a x = 0) (hb : b x = 0) (hc : ContinuousAt c x) (he : ContinuousAt e x)
    (h1 : ∀ᶠ t in 𝓝 x, HasDerivAt a (c t) t) (h2 : ∀ᶠ t in 𝓝 x, HasDerivAt b (e t) t) :
    HasDerivAt (fun t ↦ ∫ ω, exp (a t * X ω + b t * Y ω) * W ω ∂μ)
      (∫ ω, (c x * X ω + e x * Y ω) * W ω ∂μ) x := by
  let A := |c x| + 1
  let B := |e x| + 1
  let S := {t | HasDerivAt a (c t) t ∧ HasDerivAt b (e t) t ∧
    |a t| ≤ 1 / 16 ∧ |b t| ≤ 1 / 16 ∧ |c t| ≤ A ∧ |e t| ≤ B}
  have hs : S ∈ 𝓝 x := by
    have h3 := h1.self_of_nhds.continuousAt.abs.eventually_le_const
      (show |a x| < 1 / 16 by rw [ha]; norm_num)
    have h4 := h2.self_of_nhds.continuousAt.abs.eventually_le_const
      (show |b x| < 1 / 16 by rw [hb]; norm_num)
    have h5 := hc.abs.eventually_le_const (show |c x| < A by unfold A; linarith)
    have h6 := he.abs.eventually_le_const (show |e x| < B by unfold B; linarith)
    exact h1.and (h2.and (h3.and (h4.and (h5.and h6))))
  let F (t : ℝ) (ω : Ω) := exp (a t * X ω + b t * Y ω) * W ω
  let D (t : ℝ) (ω : Ω) :=
    exp (a t * X ω + b t * Y ω) * (c t * X ω + e t * Y ω) * W ω
  let H (ω : Ω) := exp ((|X ω| + |Y ω|) / 16) * ((A * |X ω| + B * |Y ω|) * |W ω|)
  have hX := hx.allMoments
  have hY := hy.allMoments
  have hH : Integrable H μ := (hx.envelope hy).integrable_mul
    ((((hX.abs.const_mul A).add (hY.abs.const_mul B)).mul hw.abs) 2 (by simp))
  have hd : ∀ᵐ ω ∂μ, ∀ t ∈ S, HasDerivAt (F · ω) (D t ω) t := by
    filter_upwards with ω t ht
    exact (((ht.1.mul_const (X ω)).add (ht.2.1.mul_const (Y ω))).exp).mul_const _
  have hbd : ∀ᵐ ω ∂μ, ∀ t ∈ S, ‖D t ω‖ ≤ H ω := by
    filter_upwards with ω t ht
    exact exponential_tilt_bound ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2 _ _ _
  have hm (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    ((((hX.const_mul _).add (hY.const_mul _)).integrable.aemeasurable.exp).mul
      hw.integrable.aemeasurable).aestronglyMeasurable
  have hi : Integrable (F x) μ := by simpa [F, ha, hb] using hw.integrable
  have md : AEStronglyMeasurable (D x) μ := by
    simpa [D, ha, hb] using
      (((hX.const_mul (c x)).add (hY.const_mul (e x))).mul hw).integrable.aestronglyMeasurable
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D) hs
    (.of_forall hm) hi md hbd hH hd).2
  simpa only [D, ha, hb, zero_mul, add_zero, Real.exp_zero, one_mul] using hh

end ELU
