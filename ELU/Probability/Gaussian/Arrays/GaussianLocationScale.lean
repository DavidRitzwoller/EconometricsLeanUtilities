/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Distributions.CdfStandardization
public import ELU.Probability.GaussianScale
public import ELU.Probability.GaussianTaylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normal comparison in location and log standard deviation

Only positivity is required of the two scales. The final bound on the
logarithm uses a lower bound on the ratio of variances.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Real
namespace ELU

/-- A unit Lipschitz constant for the standard normal CDF. -/
theorem gaussian_cdf_lipschitz (x y : ℝ) :
    |cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) y| ≤ |x - y| := by
  have aux (s t : ℝ) (hst : s ≤ t) :
      |cdf (gaussianReal 0 1) t - cdf (gaussianReal 0 1) s| ≤ |t - s| := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((monotone_cdf _) hst)),
      abs_of_nonneg (sub_nonneg.mpr hst)]
    have hi := stdGaussian_cdf_increment hst
    rw [div_eq_mul_inv] at hi
    have hd := mul_le_of_le_one_right (sub_nonneg.mpr hst) gaussian_peak_le_one
    linarith only [hi, hd]
  rcases le_total y x with h | h
  · exact aux _ _ h
  rw [abs_sub_comm, abs_sub_comm x]
  exact aux _ _ h

/-- Change of scale on the logarithmic parameter. The derivative is
the standard normal density times its argument. -/
theorem gaussian_cdf_log_scale (x t : ℝ) :
    |cdf (gaussianReal 0 1) (exp t * x) - cdf (gaussianReal 0 1) x| ≤ |t| := by
  let f := fun u ↦ cdf (gaussianReal 0 1) (exp u * x)
  let g := fun u ↦ gaussianPDFReal 0 1 (exp u * x) * (exp u * x)
  have hd (u : ℝ) (_ : u ∈ (univ : Set ℝ)) : HasDerivWithinAt f (g u) univ u :=
    ((gaussian_cdf_deriv (exp u * x)).comp u ((hasDerivAt_exp u).mul_const x)).hasDerivWithinAt
  have hb (u : ℝ) (_ : u ∈ (univ : Set ℝ)) : ‖g u‖ ≤ 1 := by
    unfold g
    rw [norm_eq_abs, abs_mul, abs_of_nonneg (by unfold gaussianPDFReal; positivity :
      0 ≤ gaussianPDFReal 0 1 (exp u * x)), mul_comm]
    exact (gaussian_density_weight _).trans gaussian_peak_le_one
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ 0) (mem_univ t)
  simpa [f] using he

/-- Uniform change in a normal distribution function under simultaneous
changes of mean and standard deviation. -/
theorem gaussian_cdf_location_scale (x u v : ℝ) {σ τ : ℝ} (hs : 0 < σ) (ht : 0 < τ) :
    |cdf (gaussianReal 0 1) ((x - u) / σ) - cdf (gaussianReal 0 1) ((x - v) / τ)| ≤
      |u - v| / σ + |log (σ / τ)| := by
  refine (abs_sub_le _ (cdf (gaussianReal 0 1) ((x - v) / σ)) _).trans
    (add_le_add ((gaussian_cdf_lipschitz _ _).trans ?_) ?_)
  · rw [← sub_div, sub_sub_sub_cancel_left, abs_div, abs_of_pos hs, abs_sub_comm]
  · have he := gaussian_cdf_log_scale ((x - v) / σ) (log (σ / τ))
    rw [exp_log (div_pos hs ht), show σ / τ * ((x - v) / σ) = (x - v) / τ by field_simp,
      abs_sub_comm] at he
    exact he

/-- Two closed Gaussian tails, with variances supplied as real numbers. -/
theorem gaussian_tail_location_scale (δ u v : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |(gaussianReal u a.toNNReal).real {z | δ ≤ |z|} -
      (gaussianReal v b.toNNReal).real {z | δ ≤ |z|}| ≤
      2 * (|u - v| / √a + |log (√a / √b)|) := by
  refine abs_tail_error_of_cdf (fun x ↦ ?_) δ
  rw [gaussian_cdf_standardize u ha, gaussian_cdf_standardize v hb]
  exact gaussian_cdf_location_scale x u v (sqrt_pos.mpr ha) (sqrt_pos.mpr hb)

/-- Mean value estimate for half the log variance ratio on a fixed
interval bounded away from zero. -/
theorem abs_log_sqrt_ratio_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hc1 : c ≤ 1) (h : c ≤ a / b) :
    |log (√a / √b)| ≤ (2 * c)⁻¹ * |a / b - 1| := by
  have hd (x : ℝ) (hx : x ∈ Ici c) : HasDerivWithinAt log x⁻¹ (Ici c) x :=
    (hasDerivAt_log (hc.trans_le hx).ne').hasDerivWithinAt
  have he (x : ℝ) (hx : x ∈ Ici c) : ‖x⁻¹‖ ≤ c⁻¹ := by
    rw [norm_eq_abs, abs_of_pos (inv_pos.mpr (hc.trans_le hx))]
    simpa only [one_div] using one_div_le_one_div_of_le hc (show c ≤ x from hx)
  have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd he
    (convex_Ici c) (show (1 : ℝ) ∈ Ici c from hc1) (show a / b ∈ Ici c from h)
  rw [norm_eq_abs, norm_eq_abs, log_one, sub_zero] at hl
  rw [← sqrt_div ha.le, log_sqrt (div_pos ha hb).le, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [mul_inv, mul_assoc, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hl (by norm_num)

end ELU
