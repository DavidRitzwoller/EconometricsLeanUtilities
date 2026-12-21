/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Concentration.GaussianSquareTail
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower tails of independent Gaussian squares

The arithmetic sum of variances gives the mean of the squared length.
A common upper bound on the variances suffices for the exponential
lower tail, without any lower bound on individual variances.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Finset
namespace ELU

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} {X : J → Ω → ℝ} {a : J → ℝ} {t C : ℝ}

/-- Negative tilt estimate for a sum of independent Gaussian squares. -/
theorem independent_squares_cgf (hi : iIndepFun X μ)
    (hg : ∀ j, HasGaussianLaw (X j) μ) (hm : ∀ j, μ[X j] = 0)
    (hv : ∀ j, Var[X j; μ] = a j) (ht : 0 ≤ t) :
    Integrable (fun ω ↦ exp (-t * ∑ j, X j ω ^ 2)) μ ∧
    cgf (fun ω ↦ ∑ j, X j ω ^ 2) μ (-t) ≤ -t * (∑ j, a j) + t ^ 2 * (∑ j, a j ^ 2) := by
  have := hi.isProbabilityMeasure
  let Y := fun j ω ↦ X j ω ^ 2
  have hy : iIndepFun Y μ := hi.comp (fun _ z ↦ z ^ 2) (by fun_prop)
  have hym : ∀ j, AEMeasurable (Y j) μ := fun j ↦ (hg j).aemeasurable.pow_const 2
  have he : (fun ω ↦ ∑ j, X j ω ^ 2) = ∑ j, Y j := by
    ext ω
    simp only [Finset.sum_apply, Y]
  have hb (j : J) := gaussian_square_cgf_bound (hg j) (hm j) (hv j) ht
  constructor
  · apply (mgf_pos_iff (X := fun ω ↦ ∑ j, X j ω ^ 2) (t := -t)).mp
    rw [he, hy.mgf_sum₀ hym]
    exact prod_pos fun j _ ↦ mgf_pos (hb j).1
  · rw [he, hy.cgf_sum₀ hym (fun j _ ↦ (hb j).1)]
    simp only [Finset.mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ ↦ (hb j).2

/-- Bounding the sum of squared variances by a common bound times the
sum of variances controls the remainder in the exponent. -/
theorem sum_sq_le_bound_mul_sum (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, a j ≤ C) :
    (∑ j, a j ^ 2) ≤ C * (∑ j, a j) := by
  rw [Finset.mul_sum]
  exact sum_le_sum fun j _ ↦ by rw [sq]; exact mul_le_mul_of_nonneg_right (hb j) (ha j)

/-- The probability that the sum of squares falls below half its mean
is exponentially small in the sum of variances divided by their common bound. -/
theorem independent_squares_lower_tail (hi : iIndepFun X μ)
    (hg : ∀ j, HasGaussianLaw (X j) μ) (hm : ∀ j, μ[X j] = 0)
    (hv : ∀ j, Var[X j; μ] = a j) (hc : 0 < C) (hb : ∀ j, a j ≤ C) :
    μ.real {ω | (∑ j, X j ω ^ 2) ≤ (∑ j, a j) / 2} ≤
      exp (-((∑ j, a j) / (16 * C))) := by
  have := hi.isProbabilityMeasure
  let t := 1 / (4 * C)
  have ht : 0 < t := by unfold t; positivity
  have ha : ∀ j, 0 ≤ a j := fun j ↦ (variance_nonneg _ _).trans_eq (hv j)
  obtain ⟨hint, hcgf⟩ := independent_squares_cgf hi hg hm hv ht.le
  refine (measure_le_le_exp_cgf (X := fun ω ↦ ∑ j, X j ω ^ 2) _
    (neg_nonpos.mpr ht.le) hint).trans (Real.exp_le_exp.mpr ?_)
  have he := mul_le_mul_of_nonneg_left (sum_sq_le_bound_mul_sum ha hb) (sq_nonneg t)
  have heq : - -t * ((∑ j, a j) / 2) + (-t * (∑ j, a j) + t ^ 2 * (C * ∑ j, a j)) =
      -((∑ j, a j) / (16 * C)) := by
    unfold t
    field_simp
    ring
  linarith

end ELU
