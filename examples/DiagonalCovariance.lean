import ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalCovariance
import ELU.Probability.Gaussian.Likelihood.VariancePath
import Mathlib.Tactic.Linarith

open ELU Real MeasureTheory Set

-- Product screening on overlapping pairs under unequal variance changes.
example (p : Fin 3 → ℝ) (hp : ∀ i, |p i| ≤ 1 / 2) (δ : ℝ) :
    let A := {x : Fin 3 → ℝ | δ ≤ |x 0 * x 1|}
    let B := {x : Fin 3 → ℝ | δ ≤ |x 0 * x 2|}
    |eventCov (diagonalNormal (fun i ↦ 1 + p i)) A B - eventCov (diagonalNormal 1) A B -
      diagonalCovMean A B 1 p| ≤ 374 * quadraticLevel 3 1 ^ 2 := by
  intro A B
  let U := fun t i ↦ variancePath 1 (p i) t
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i) : 1 / 2 ≤ U t i := by
    unfold U variancePath
    nlinarith [ht.1, ht.2, (abs_le.mp (hp i)).1]
  have hu (t) (ht : t ∈ Icc (0 : ℝ) 1) (i) : 0 < U t i := by linarith [hs t ht i]
  have hr (t) (ht : t ∈ Icc (0 : ℝ) 1) (i) : |p i / U t i| ≤ 1 := by
    rw [abs_div, abs_of_pos (hu t ht i), div_le_iff₀ (hu t ht i), one_mul]
    exact (hp i).trans (hs t ht i)
  have hA : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
  have hB : MeasurableSet B := measurableSet_le measurable_const (by fun_prop)
  have hh := diagonalCov_remainder hA hB hu (fun t i ↦ hasDerivAt_variancePath 1 (p i) t)
    zero_le_one hr (le_refl 1) (exp_le_one_iff.mpr (by norm_num)) (fun _ _ ↦ measureReal_le_one)
  simpa only [U, variancePath, one_mul, zero_mul, add_zero, one_pow, mul_one, Fintype.card_fin]
    using! hh
