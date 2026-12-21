import ELU.Probability.Gaussian.Concentration.GaussianChiControl
import ELU.Probability.Moments.QuadraticEventMoment
import Mathlib.Tactic.Ring

open ELU MeasureTheory Real

-- The event may use both coordinates. Only the first coordinate
-- enters the energy in the integral.
example {d : ℕ} {L : ℝ} (hL : 1 ≤ L) (A : Set (PairSample d))
    (h : (varianceSample d 1 1).real A ≤ exp (-L)) :
    (∫ z in A, (leftSquares z - d) ^ 2 ∂varianceSample d 1 1) ≤
      256 * quadraticLevel d L ^ 2 * exp (-L) := by
  have he := (leftChi_control d one_pos one_pos).event_second hL A
  simp only [leftChi, div_one] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (add_le_add_left h (exp (-L)))
    (by positivity : 0 ≤ 128 * quadraticLevel d L ^ 2)).trans ?_)
  exact le_of_eq (by ring)
