/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.QuadraticForms.IndependentFourth
public import ELU.Probability.Gaussian.Moments.GaussianMoments
import ELU.Probability.Gaussian.Moments.GaussianProductFourth
import Mathlib.Tactic.Ring

/-!
# Fourth moment of a centered squared normal
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

theorem weighted_square_fourth (h : HasGaussianLaw X μ) (hm : μ[X] = 0)
    (hv : Var[X; μ] = 1) (a : ℝ) :
    let Z := fun ω ↦ a * (X ω ^ 2 - 1)
    AllMoments μ Z ∧ μ[Z] = 0 ∧ (∫ ω, Z ω ^ 4 ∂μ) = 15 * Var[Z; μ] ^ 2 := by
  have := h.isProbabilityMeasure
  have hx := allMoments_gaussian h
  have hw := hx.pow 2
  have hc := allMoments_const (μ := μ) 1
  have he : (∫ ω, X ω ^ 2 ∂μ) = 1 := by
    rw [← hv, variance_eq_integral h.aemeasurable, hm]
    simp
  refine ⟨(hw.sub hc).const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, integral_sub hw.integrable hc.integrable, he]
    simp
  · have hvar : Var[fun ω ↦ X ω ^ 2; μ] = 2 := by
      rw [variance_eq_sub (hw 2 (by simp)), he]
      simp only [Pi.pow_apply, ← pow_mul, Nat.reduceMul, gaussian_fourth h hm, hv]
      norm_num
    have hp (x : ℝ) : (a * (x ^ 2 - 1)) ^ 4 =
        a ^ 4 * (x ^ 8 + ((-4) * x ^ 6 + (6 * x ^ 4 + ((-4) * x ^ 2 + 1)))) := by ring
    have h1 := (hw.const_mul (-4)).add hc
    have h2 := ((hx.pow 4).const_mul 6).add h1
    have h3 := ((hx.pow 6).const_mul (-4)).add h2
    rw [variance_const_mul, variance_sub_const hw.integrable.aestronglyMeasurable, hvar]
    simp_rw [hp]
    rw [integral_const_mul, integral_add (hx.pow 8).integrable h3.integrable,
      integral_add ((hx.pow 6).const_mul (-4)).integrable h2.integrable,
      integral_add ((hx.pow 4).const_mul 6).integrable h1.integrable,
      integral_add (hw.const_mul (-4)).integrable hc.integrable, integral_const_mul,
      integral_const_mul, integral_const_mul, gaussian_eighth h hm, gaussian_sixth h hm,
      gaussian_fourth h hm, hv, he, integral_const, probReal_univ, one_smul]
    ring

end ELU
