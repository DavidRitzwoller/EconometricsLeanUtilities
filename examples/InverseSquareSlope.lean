import ELU.Analysis.Differentiation.InverseSquareSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open ELU Set

-- Two independent blocks give the sum of the two relative derivatives.
-- Only continuity of the chosen branch is assumed, also at the endpoints.
example {φ u v : ℝ → ℂ} {a b : ℂ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hc : ContinuousOn φ (Icc 0 1)) (hu : HasDerivAt u a x) (hv : HasDerivAt v b x)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, φ t ^ 2 * (u t * v t) = 1) :
    HasDerivWithinAt φ (-(a / u x + b / v x) / 2 * φ x) (Icc (0 : ℝ) 1) x := by
  have hp := mul_ne_zero_iff.mp ((he x hx).trans_ne one_ne_zero)
  obtain ⟨hn,hm⟩ := mul_ne_zero_iff.mp hp.2
  refine hasDerivWithinAt_inv_sq (hc x hx) hx he ?_
  convert (hu.mul hv).hasDerivWithinAt using 1
  field_simp
