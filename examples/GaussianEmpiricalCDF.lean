import ELU.Statistics.EmpiricalDistributions.GaussianEmpiricalCDF

open ELU MeasureTheory ProbabilityTheory

-- The rows are independent. The n² row inner products need not be.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n d : ℕ} [NeZero n] {Z : Ω → Fin d → Fin n → ℝ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hz : GaussianArray μ Z 1 B) (hm : Measurable Z) (x : ℝ) :
    Var[fun ω ↦ empiricalCDF (fun p : Fin n × Fin n ↦
      (∑ a, Z ω a p.1 * Z ω a p.2) / d) x; μ] ≤ 4 / n := by
  have hs (i : Fin n) :
      (Finset.univ.filter (fun j ↦ j ≠ i ∧ (1 : Matrix (Fin n) (Fin n) ℝ) i j ≠ 0)).card ≤ 0 := by
    simp [Matrix.one_apply, eq_comm]
  simpa using hz.variance_gram_empiricalCDF hm hs (f := fun y ↦ y / d) (by fun_prop) x
