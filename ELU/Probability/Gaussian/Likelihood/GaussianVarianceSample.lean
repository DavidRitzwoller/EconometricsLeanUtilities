/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Likelihood.GaussianVarianceDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# Likelihood identity for independent bivariate normal observations

In a fixed orthogonal basis the two variances are scalar parameters.
The two sums of squares are the sufficient statistics.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal
namespace ELU

variable {d : ℕ} {u v s t : ℝ}

/-- Standard sample space of paired observations. -/
abbrev PairSample (d : ℕ) := Fin d → ℝ × ℝ

/-- Product law of independent centered normals with two variances. -/
noncomputable abbrev varianceSample (d : ℕ) (u v : ℝ) : Measure (PairSample d) :=
  Measure.pi (fun _ : Fin d ↦ normalPair u v)

noncomputable def leftSquares (z : PairSample d) : ℝ := ∑ i, (z i).1 ^ 2

noncomputable def rightSquares (z : PairSample d) : ℝ := ∑ i, (z i).2 ^ 2

theorem measurable_leftSquares : Measurable (leftSquares (d := d)) := by
  unfold leftSquares
  fun_prop

theorem measurable_rightSquares : Measurable (rightSquares (d := d)) := by
  unfold rightSquares
  fun_prop

/-- Add scalar log ratios to obtain the sample log ratio. -/
theorem sum_varianceLogRatio (x : Fin d → ℝ) (v u : ℝ) :
    (∑ i, varianceLogRatio 1 v u (x i ^ 2)) =
      varianceLogRatio d v u (∑ i, x i ^ 2) := by
  simp only [varianceLogRatio, Nat.cast_one, one_mul, ← sum_div, sum_add_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]

/-- Change of both variances on the entire product space. -/
theorem varianceSample_change (d : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hs : 0 < s) (ht : 0 < t) :
    varianceSample d s t = (varianceSample d u v).withDensity
      (fun z ↦ ENNReal.ofReal (exp (varianceLogRatio d u s (leftSquares z) +
        varianceLogRatio d v t (rightSquares z)))) := by
  let f (z : ℝ × ℝ) := exp (varianceLogRatio 1 u s (z.1 ^ 2) +
    varianceLogRatio 1 v t (z.2 ^ 2))
  have hf : Measurable f := by unfold f varianceLogRatio; fun_prop
  have he := pi_product_density (fun _ : Fin d ↦ normalPair u v)
    (fun _ ↦ normalPair s t) (fun _ ↦ f) (fun _ ↦ hf)
    (fun _ _ ↦ (exp_pos _).le) (fun _ ↦ normalPair_change_variance hu hv hs ht)
  have hh (z : PairSample d) : (∏ i, f (z i)) =
      exp (varianceLogRatio d u s (leftSquares z) +
        varianceLogRatio d v t (rightSquares z)) := by
    unfold f leftSquares rightSquares
    rw [← Real.exp_sum, sum_add_distrib, sum_varianceLogRatio (fun i ↦ (z i).1),
      sum_varianceLogRatio (fun i ↦ (z i).2)]
  simpa only [hh] using he

theorem integral_varianceSample_change (hu : 0 < u) (hv : 0 < v) (hs : 0 < s) (ht : 0 < t)
    (f : PairSample d → ℝ) :
    (∫ z, f z ∂varianceSample d s t) =
      ∫ z, exp (varianceLogRatio d u s (leftSquares z) +
        varianceLogRatio d v t (rightSquares z)) * f z ∂varianceSample d u v := by
  rw [varianceSample_change d hu hv hs ht,
    integral_withDensity_eq_integral_toReal_smul (by
      unfold varianceLogRatio leftSquares rightSquares; fun_prop) (by simp)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

end ELU
