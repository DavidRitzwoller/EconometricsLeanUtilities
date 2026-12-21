/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Arrays.GaussianPair
public import ELU.Probability.Gaussian.Moments.GaussianMoments
public import ELU.Probability.Moments.AllMoments
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Product moments of a centered Gaussian pair

These formulas allow perfectly correlated variables and zero variances.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
  {a b c : ℝ}

theorem GaussianPair.product_moments (h : GaussianPair μ X Y a b c) :
    AllMoments μ (fun ω ↦ X ω * Y ω) :=
  (allMoments_gaussian h.gaussian.fst).mul (allMoments_gaussian h.gaussian.snd)

theorem GaussianPair.product_mean (h : GaussianPair μ X Y a b c) :
    (∫ ω, X ω * Y ω ∂μ) = c := by
  have := h.gaussian.isProbabilityMeasure
  rw [← h.cov, covariance_eq_sub h.gaussian.fst.memLp_two h.gaussian.snd.memLp_two,
    h.mean_left, zero_mul, sub_zero]
  rfl

/-- Two of the three pairings have a cross-covariance on each edge. -/
theorem GaussianPair.product_second (h : GaussianPair μ X Y a b c) :
    (∫ ω, (X ω * Y ω) ^ 2 ∂μ) = a * b + 2 * c ^ 2 := by
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  let Z (ω : Ω) (i : Fin 2) := if i = 0 then X ω else Y ω
  have hg : HasGaussianLaw Z μ := by
    convert h.gaussian.map (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then A else B)
      using 1
    funext ω i
    fin_cases i <;> rfl
  have hm (i : Fin 2) : (∫ ω, Z ω i ∂μ) = 0 := by
    fin_cases i <;> simp [Z, h.mean_left, h.mean_right]
  have he := gaussian_fourth_mixed hg hm 0 0 1 1
  simp only [Z, ite_eq_left (rfl : (0 : Fin 2) = 0), ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
    covariance_self h.gaussian.fst.aemeasurable,
    covariance_self h.gaussian.snd.aemeasurable, h.var_left, h.var_right, h.cov] at he
  rw [show (fun ω ↦ (X ω * Y ω) ^ 2) = (fun ω ↦ X ω * X ω * Y ω * Y ω) by
    funext ω; ring, he]
  ring

/-- The variance of the product is the product of the marginal variances
plus the square of the covariance. -/
theorem GaussianPair.product_centered_second (h : GaussianPair μ X Y a b c) :
    (∫ ω, (X ω * Y ω - c) ^ 2 ∂μ) = a * b + c ^ 2 := by
  have := h.gaussian.isProbabilityMeasure
  have hz := h.product_moments 2 (by simp)
  have he := variance_eq_sub hz
  rw [variance_eq_integral hz.aemeasurable, h.product_mean] at he
  simp only [Pi.pow_apply, h.product_second] at he
  rw [he]
  ring

end ELU
