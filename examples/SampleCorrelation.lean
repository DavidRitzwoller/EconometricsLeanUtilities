import ELU.Statistics.Covariance.SampleCovariance
open ELU MeasureTheory ProbabilityTheory

-- In an orthogonal two-column design the variance is the row
-- Frobenius sum. Repeating the label doubles that variance.
example {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} {X : Ω → Fin 2 → I → ℝ} {A : Matrix I I ℝ}
    (h : GaussianArray μ X A 1) :
    Var[fun ω ↦ ∑ i, X ω 0 i ^ 2; μ] =
      2 * Var[fun ω ↦ ∑ i, X ω 0 i * X ω 1 i; μ] := by
  simp only [sq, (h.innerProduct_moments 0 0).2.2, (h.innerProduct_moments 0 1).2.2]
  simp [one_add_one_eq_two]

-- If the target correlation is zero, a small empirical perturbation
-- leaves at least half the sample variance unexplained.
example {n : ℕ} (x y : Fin n → ℝ) (hx : |sampleCov x x - 1| ≤ 1 / 64)
    (hy : |sampleCov y y - 1| ≤ 1 / 64) (ht : |sampleCov x y| ≤ 1 / 64) :
    1 / 2 ≤ 1 - sampleCorrelation x y ^ 2 :=
  (sampleCorrelation_separation x y zero_lt_one (r := 0) (by simp)
    hx hy (by simpa using ht)).1
