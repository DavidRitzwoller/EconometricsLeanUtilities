import ELU.Literature.Pinsker.Theorem
import ELU.Probability.Gaussian.Likelihood.DiagonalGaussian

open ELU MeasureTheory Real

example (Ω : Type*) [MeasurableSpace Ω] : ExponentialPinsker Ω :=
  pinsker_exponential Ω

-- One coordinate of variance two compared with unit variance.
example (A : Set (Unit → ℝ)) (ha : MeasurableSet A) :
    |(diagonalNormal (fun _ ↦ 2)).real A - (diagonalNormal 1).real A| ≤
      √(((1 - log 2) / 2) / 2) := by
  have hp (i : Unit) : 0 < (fun _ : Unit ↦ (2 : ℝ)) i := by norm_num
  have ht := pinsker_exponential (Unit → ℝ) (diagonalNormal 1)
    (diagonalNormal (fun _ ↦ 2)) _ (measurable_diagonalLogRatio _ _)
    (diagonalLogRatio_integrable _ (fun i ↦ (hp i).le))
    (diagonalNormal_change (fun _ ↦ one_pos) hp) A ha
  rw [diagonalLogRatio_mean hp] at ht
  simpa [show (2 : ℝ) - 1 = 1 by norm_num] using ht
