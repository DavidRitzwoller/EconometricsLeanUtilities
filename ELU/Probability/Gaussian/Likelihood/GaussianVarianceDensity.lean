/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Likelihood.ProductDensity
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Log likelihood ratio for centered real normals of different variances

The log ratio depends on the observation through its square. The
same formula with the sum of squares applies to independent copies.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal
namespace ELU

variable {u v : ℝ}

/-- Centered Gaussian measure indexed by a real variance. -/
noncomputable abbrev zeroNormal (v : ℝ) : Measure ℝ :=
  gaussianReal 0 v.toNNReal

/-- Log likelihood ratio for d draws with sum of squares Q when
changing the variance from v to u. -/
noncomputable def varianceLogRatio (d : ℕ) (v u Q : ℝ) : ℝ :=
  (d * (log v - log u) + (v⁻¹ - u⁻¹) * Q) / 2

theorem varianceLogRatio_self (d : ℕ) (v Q : ℝ) : varianceLogRatio d v v Q = 0 := by
  simp [varianceLogRatio]

theorem gaussianPDFReal_change_variance (hv : 0 < v) (hu : 0 < u) (x : ℝ) :
    gaussianPDFReal 0 u.toNNReal x =
      gaussianPDFReal 0 v.toNNReal x * exp (varianceLogRatio 1 v u (x ^ 2)) := by
  have he (r : ℝ) (hr : 0 < r) : exp (log r / 2) = √r := by
    rw [← Real.log_sqrt hr.le, Real.exp_log (sqrt_pos_of_pos hr)]
  have hπ : 0 < 2 * Real.pi := by positivity
  have ha : -(x ^ 2) / (2 * v) + varianceLogRatio 1 v u (x ^ 2) =
      log v / 2 - log u / 2 + -(x ^ 2) / (2 * u) := by
    simp only [varianceLogRatio, Nat.cast_one]
    field_simp
    ring
  simp only [gaussianPDFReal, Real.coe_toNNReal u hu.le, Real.coe_toNNReal v hv.le,
    sub_zero, Real.sqrt_mul hπ.le]
  rw [mul_assoc, ← Real.exp_add, ha, Real.exp_add, Real.exp_sub, he v hv, he u hu]
  field_simp

/-- Change the variance by weighting the old law with its likelihood ratio. -/
theorem zeroNormal_change_variance (hv : 0 < v) (hu : 0 < u) :
    zeroNormal u = (zeroNormal v).withDensity
      (fun x ↦ ENNReal.ofReal (exp (varianceLogRatio 1 v u (x ^ 2)))) := by
  rw [zeroNormal, zeroNormal, gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.mpr hu).ne',
    gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.mpr hv).ne',
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by unfold varianceLogRatio; fun_prop)]
  congr 1
  funext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, gaussianPDFReal_change_variance hv hu,
    ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

/-- Two independent centered normals with possibly different variances. -/
noncomputable abbrev normalPair (u v : ℝ) : Measure (ℝ × ℝ) :=
  (zeroNormal u).prod (zeroNormal v)

theorem normalPair_change_variance {s t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hs : 0 < s) (ht : 0 < t) :
    normalPair s t = (normalPair u v).withDensity (fun z ↦ ENNReal.ofReal
      (exp (varianceLogRatio 1 u s (z.1 ^ 2) + varianceLogRatio 1 v t (z.2 ^ 2)))) := by
  rw [normalPair, zeroNormal_change_variance hu hs, zeroNormal_change_variance hv ht,
    prod_withDensity (by unfold varianceLogRatio; fun_prop) (by unfold varianceLogRatio; fun_prop)]
  simp only [normalPair, Real.exp_add, ENNReal.ofReal_mul (exp_pos _).le]

end ELU
