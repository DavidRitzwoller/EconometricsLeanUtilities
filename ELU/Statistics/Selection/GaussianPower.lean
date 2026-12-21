/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Distributions.CdfStandardization
public import ELU.Probability.GaussianTaylor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-sided Gaussian power with a level-dependent variance

At variance v (1 + x²), the standardized absolute mean increases
and the standardized threshold decreases as the absolute mean grows.
At fixed standardized threshold, the derivative is a difference
of standard Gaussian densities.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Real
namespace ELU

noncomputable def normalPower (t x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (-t - x) + 1 - cdf (gaussianReal 0 1) (t - x)

theorem normalPower_deriv (t x : ℝ) :
    HasDerivAt (normalPower t)
      (gaussianPDFReal 0 1 (t - x) - gaussianPDFReal 0 1 (-t - x)) x := by
  have h₁ := (gaussian_cdf_deriv (-t - x)).comp x ((hasDerivAt_id' x).const_sub (-t))
  have h₂ := (gaussian_cdf_deriv (t - x)).comp x ((hasDerivAt_id' x).const_sub t)
  convert (h₁.add_const 1).sub h₂ using 1
  · funext y
    simp [normalPower, add_comm]
  · ring

theorem normalPower_mono {t : ℝ} (ht : 0 ≤ t) :
    MonotoneOn (normalPower t) (Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x _ ↦ (normalPower_deriv t x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (normalPower_deriv t x).hasDerivWithinAt)
  intro x hx
  have hx' : 0 ≤ x := interior_subset hx
  apply sub_nonneg.mpr
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  nlinarith [mul_nonneg ht hx']

theorem normalPower_anti (x : ℝ) : Antitone (fun t ↦ normalPower t x) := by
  intro t u h
  apply sub_le_sub
  · exact add_le_add_left ((monotone_cdf _) (sub_le_sub_right (neg_le_neg h) _)) _
  · exact (monotone_cdf _) (sub_le_sub_right h _)

theorem gaussianReal_power {δ v : ℝ} (hδ : 0 < δ) (hv : 0 < v) (x : ℝ) :
    (gaussianReal x v.toNNReal).real {z | δ ≤ |z|} = normalPower (δ / √v) (x / √v) := by
  have : NullSingletonClass (gaussianReal x v.toNNReal) :=
    nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr hv).ne'
  rw [abs_tail_eq_cdf _ hδ, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real,
    gaussian_cdf_standardize x hv, gaussian_cdf_standardize x hv, normalPower,
    sub_div, sub_div, neg_div]

theorem gaussianReal_tail_abs (δ x v : ℝ) :
    (gaussianReal x v.toNNReal).real {z | δ ≤ |z|} =
      (gaussianReal |x| v.toNNReal).real {z | δ ≤ |z|} := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h, ← gaussianReal_map_neg, measureReal_def, measureReal_def,
    Measure.map_apply measurable_neg (measurableSet_le measurable_const (by fun_prop))]
  congr 2
  ext z
  simp

theorem gaussianReal_power_mono (δ : ℝ) {v : ℝ} (hv : 0 < v) :
    MonotoneOn (fun x : ℝ ↦ (gaussianReal x (v * (1 + x ^ 2)).toNNReal).real
      {z | δ ≤ |z|}) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  rcases le_or_gt δ 0 with hd | hd
  · have he : {z : ℝ | δ ≤ |z|} = Set.univ :=
      Set.eq_univ_of_forall fun z ↦ hd.trans (abs_nonneg z)
    simp [he]
  have hx' : 0 < v * (1 + x ^ 2) := by positivity
  have hy' : 0 < v * (1 + y ^ 2) := by positivity
  dsimp only
  rw [gaussianReal_power hd hx', gaussianReal_power hd hy']
  refine le_trans ((normalPower_mono (by positivity))
    (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) ?_)
    (normalPower_anti _ ?_)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, div_pow, sq_sqrt hx'.le, sq_sqrt hy'.le, div_le_div_iff₀ hx' hy']
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) hv.le]
  · gcongr

end ELU
