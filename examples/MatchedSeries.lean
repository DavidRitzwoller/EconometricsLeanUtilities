import ELU.Analysis.Series.MixedLaplaceSeries

open ELU MeasureTheory Real

-- A Laplace transform comparison on the interval, without a
-- Gaussian model. The factorial makes the coefficient bound one.
example {I : Type*} [Finite I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {x : I → ℝ} {p₀ p₁ : PMF I} {L : ℕ}
    (hm : MatchedMoments L x p₀.toMeasure p₁.toMeasure) (hL : 1 ≤ L)
    {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |(∫ i, exp (t * x i) ∂p₁.toMeasure) - ∫ i, exp (t * x i) ∂p₀.toMeasure| ≤
      |t| / L ^ 2 + (1 / 2 : ℝ) ^ L := by
  have hs := signed_exp_series p₀ p₁ x (fun _ : Unit ↦ 1) t
  simp only [mul_one, one_pow, Fintype.expect_const] at hs
  have hc (j : ℕ) : |(1 : ℝ) / j.factorial| ≤ (1 : ℝ) ^ j * 1 := by
    have hj : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
    rw [abs_of_nonneg (by positivity), one_pow, mul_one]
    exact div_le_one_of_le₀ hj (by positivity)
  simpa using hm.series_bound hL (b := 1) (s := 1) (r := 1)
    (by simpa using ht) zero_le_one zero_le_one (by simp) (fun j _ ↦ hc j) hs
