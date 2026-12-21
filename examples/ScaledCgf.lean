import ELU.Asymptotics.ModerateDeviations.ScaledCgf
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp

open ELU Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

-- The log moment transform of a tilted standard Gaussian has a linear
-- term with coefficient equal to the tilt and the original quadratic part.
example (t u : ℝ) :
    cgf id ((gaussianReal 0 1).tilted (fun x ↦ t * id x)) u = t * u + u ^ 2 / 2 := by
  rw [cgf_tilted_eq (μ := gaussianReal 0 1) (X := id) (t := t) (u := u)
    (integrable_exp_mul_gaussianReal t)
    (integrable_exp_mul_gaussianReal (t + u)), cgf_gaussianReal HasLaw.id, cgf_gaussianReal HasLaw.id]
  simp only [NNReal.coe_one]
  ring

-- At speed v the Gaussian variance is the reciprocal of v.
example (v : ℕ → ℝ) (hv : Tendsto v atTop atTop) :
    ScaledCgf atTop (fun i ↦ gaussianReal 0 ((v i)⁻¹).toNNReal) (fun _ ↦ id) v
      (fun t ↦ t ^ 2 / 2) := by
  refine ⟨hv, fun t ↦ Eventually.of_forall fun i ↦ integrable_exp_mul_gaussianReal _, ?_⟩
  intro t
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hv.eventually (eventually_gt_atTop 0)] with i hi
  rw [cgf_gaussianReal HasLaw.id, Real.coe_toNNReal _ (inv_nonneg.mpr hi.le)]
  field_simp
  ring
