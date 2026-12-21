import ELU.Probability.Gaussian.Comparison.GaussianArrayComparison
import ELU.Probability.Gaussian.Likelihood.RelativeCovariance
import Mathlib.Tactic.Linarith

open ELU Matrix MeasureTheory Real

-- Four observations and one variance perturbed by a nonnegative amount.
-- The factor of two from the number of observations cancels the denominator.
example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'}
    {X : Ω → Fin 4 → Unit → ℝ} {Y : Ω' → Fin 4 → Unit → ℝ}
    {e : ℝ} (he : 0 ≤ e)
    (h : GaussianArray μ X 1 1)
    (g : GaussianArray ν Y (diagonal (fun _ ↦ 1 + e)) 1)
    {A B : Set (Fin 4 → Unit → ℝ)} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    |eventCov (ν.map Y) A B - eventCov (μ.map X) A B| ≤ 9 * e := by
  have hp : (diagonal (fun _ : Unit ↦ (1 : ℝ) + e)).PosDef :=
    Matrix.PosDef.diagonal (by intro; linarith)
  have hl (x : Unit → ℝ) : 1 * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * (1 : Matrix Unit Unit ℝ) i j * x j := by
    simp [sq]
  have ht := h.eventCov_distance g Matrix.PosDef.one hp one_pos hl ha hb
  refine ht.trans ?_
  have hs : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [Real.sqrt_sq he, hs]
