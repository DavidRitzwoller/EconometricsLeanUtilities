import ELU.Probability.Gaussian.Perturbation.Derivatives.ScoreComponents
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open ELU Matrix MeasureTheory

-- A common row sign leaves the magnitude of the inner product
-- unchanged. An off-diagonal perturbation has zero first order effect.
example {d : ℕ} (w : Fin d → ℝ) (δ : ℝ) (i j : Fin 2) {x : ℝ} (hx : |x| < 1) :
    let E := weightedGramEvent (I := Fin 2) w δ 0 1
    leftMarginalScore 1 1 (Matrix.single i j x) 1 E E
      (Matrix.single 0 1 1 + Matrix.single 1 0 1) = 0 := by
  intro E
  have hm : MeasurableSet E := measurableSet_weightedGramEvent _ _ _ _
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1 + Matrix.single 1 0 1
  have hh : H.IsHermitian := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [H]
  have hp : (pairedCov ((1 : ℝ) • 1) 1 (Matrix.single i j x)).PosSemidef := by
    rw [one_smul]
    exact ((paired_single_lower i j x).posDef (by linarith)).posSemidef
  have ht := leftMarginalScore_components hp 1 hm hm
    (rowSignInvariant_weightedGramEvent w δ 0 1) hh
  simpa [Fin.sum_univ_two, H] using ht
