/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Moments.GaussianProductMGF
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The negative log moment transform of a Gaussian square

Allow variance zero throughout. The elementary bound on log(1+x)
gives an upper bound with a quadratic remainder at every negative tilt.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace ELU

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {v t : ℝ}

/-- Distributional representation by scaling one standard normal. -/
theorem centered_gaussian_map (h : HasGaussianLaw X μ) (hm : μ[X] = 0) (hv : Var[X; μ] = v) :
    μ.map X = (gaussianReal 0 1).map (fun x ↦ √v * x) := by
  have hp : 0 ≤ v := hv ▸ variance_nonneg X μ
  rw [h.map_eq_gaussianReal, hm, hv, gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  exact (Real.coe_toNNReal v hp).trans (Real.sq_sqrt hp).symm

/-- Exact Laplace transform of a centered Gaussian square. -/
theorem gaussian_square_mgf (h : HasGaussianLaw X μ) (hm : μ[X] = 0)
    (hv : Var[X; μ] = v) (ht : 0 ≤ t) :
    mgf (fun ω ↦ X ω ^ 2) μ (-t) = (√(1 + 2 * t * v))⁻¹ := by
  have hp : 0 ≤ v := hv ▸ variance_nonneg X μ
  have he : 1 - 2 * (-t * v) = 1 + 2 * t * v := by ring
  have hu : 0 < 1 - 2 * (-t * v) := by rw [he]; positivity
  let f := fun x : ℝ ↦ exp (-t * x ^ 2)
  change (∫ ω, f (X ω) ∂μ) = _
  rw [← integral_map h.aemeasurable (show AEStronglyMeasurable f (μ.map X) by
      unfold f; fun_prop), centered_gaussian_map h hm hv, integral_map (by fun_prop)
      (by unfold f; fun_prop), ← he, ← integral_exp_sq_standard hu]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [f, mul_pow, Real.sq_sqrt hp, mul_assoc]

/-- The second-order lower bound on the logarithm follows from the
rational lower bound valid on the positive half-line. -/
theorem log_one_add_quadratic_lower {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ log (1 + x) := by
  refine le_trans ?_ (le_log_one_add_of_nonneg hx)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [pow_nonneg hx 3]

/-- Integrability and a quantitative negative cumulant bound. -/
theorem gaussian_square_cgf_bound (h : HasGaussianLaw X μ) (hm : μ[X] = 0)
    (hv : Var[X; μ] = v) (ht : 0 ≤ t) :
    Integrable (fun ω ↦ exp (-t * X ω ^ 2)) μ ∧
    cgf (fun ω ↦ X ω ^ 2) μ (-t) ≤ -t * v + t ^ 2 * v ^ 2 := by
  have := h.isProbabilityMeasure
  have hp : 0 ≤ v := hv ▸ variance_nonneg X μ
  have he := gaussian_square_mgf h hm hv ht
  constructor
  · apply (mgf_pos_iff (X := fun ω ↦ X ω ^ 2) (t := -t)).mp
    rw [he]
    positivity
  · rw [cgf, he, Real.log_inv, Real.log_sqrt (by positivity)]
    linarith [log_one_add_quadratic_lower (by positivity : 0 ≤ 2 * t * v)]

end ELU
