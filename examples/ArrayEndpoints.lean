import ELU.Probability.Gaussian.Perturbation.Derivatives.ArrayEndpoints
import ELU.Probability.Gaussian.Perturbation.Derivatives.ArrayLinear
import Mathlib.Tactic.Linarith

open ELU Matrix MeasureTheory Real

-- If every variance is fixed, a row-sign invariant event has no linear
-- change. The remainder depends on the two observed endpoint masses.
example {d n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {r L : ℝ}
    (hh : H.IsHermitian) (hz : ∀ i, H i i = 0) (hr : 0 ≤ r)
    (he : ∀ i k, |H i k| ≤ r) (hs : n * r ≤ 3 / 4) (hl : 1 ≤ L)
    (w : Fin d → ℝ) (δ : ℝ) (i k : Fin n) :
    let E := weightedGramEvent w δ i k
    let z := (centeredArrayLaw (Fin d) 1).real E
    let y := (centeredArrayLaw (Fin d) (1 + H)).real E
    |y - z| ≤ 3 * exp 1 * (4 * (4 * (n * r)) * quadraticLevel (d * n) L) ^ 2 *
      (z + y + 2 * exp (-L)) := by
  intro E z y
  have hm : MeasurableSet E := measurableSet_weightedGramEvent _ _ _ _
  have h0 : arrayScoreMean E H = 0 := by
    rw [(rowSignInvariant_weightedGramEvent w δ i k).scoreMean hm]
    simp [hz]
  have hb := (arrayProb_endpoints hm hh
    (by positivity : 0 ≤ (Fintype.card (Fin n) : ℝ) * r)
    (by simpa using hs) (eigenvalue_abs_of_entry hh hr he) hl).2
  simpa only [h0, sub_zero, Fintype.card_prod, Fintype.card_fin] using hb
