import ELU.Probability.Gaussian.Likelihood.VarianceScoreBound
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

open ELU Real MeasureTheory

-- Transfer variance from right to left. The comparison event stays
-- fixed while its probability changes.
example (d : ℕ) (A : Set (PairSample d))
    (h : A = {z | rightSquares z ≤ leftSquares z}) :
    HasDerivAt (fun t ↦ varianceProb A (1+t) (1-t)) (scoreMean A 1 1 1 (-1)) 0 ∧
    HasDerivAt (fun t ↦ scoreMean A (1+t) (1-t) 1 (-1)) (scoreSecond A 1 1 1 (-1)) 0 ∧
    |scoreSecond A 1 1 1 (-1)| ≤
      258 * 1 ^ 2 * quadraticLevel d 1 ^ 2 * (varianceProb A 1 1 + exp (-1)) := by
  have hA : MeasurableSet A := by
    rw [h]
    exact measurableSet_le measurable_rightSquares measurable_leftSquares
  have hU (t : ℝ) : HasDerivAt (fun r : ℝ ↦ 1+r) 1 t := (hasDerivAt_id' t).const_add 1
  have hV (t : ℝ) : HasDerivAt (fun r : ℝ ↦ 1-r) (-1) t := (hasDerivAt_id' t).const_sub 1
  have hu : (0 : ℝ) < 1 + 0 := by norm_num
  have hv : (0 : ℝ) < 1 - 0 := by norm_num
  refine ⟨?_, ?_, scoreSecond_bound A one_pos one_pos (by norm_num) (by norm_num) le_rfl⟩
  · simpa only [add_zero, sub_zero] using
      hasDerivAt_varianceProb (x := 0) (U := fun t ↦ 1+t) (V := fun t ↦ 1-t) hu hv hU hV hA
  · simpa only [add_zero, sub_zero] using
      hasDerivAt_scoreMean (x := 0) (U := fun t ↦ 1+t) (V := fun t ↦ 1-t) hu hv hU hV hA
