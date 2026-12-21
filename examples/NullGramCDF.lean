import ELU.Asymptotics.NormalApproximation.NullGramCDF

open ELU MeasureTheory ProbabilityTheory Real

-- At the true variance only the Berry–Esseen error remains.
example {Ω I : Type} [MeasurableSpace Ω] [Finite I] {μ : Measure Ω}
    {d : ℕ} {X : Ω → Fin d → I → ℝ} {A : Matrix I I ℝ} {B : Matrix (Fin d) (Fin d) ℝ}
    {C K : ℝ} (h : GaussianArray μ X A B) (hb : B.PosDef)
    (hB : BerryEsseen.{0} C) (hC : 0 ≤ C) (i k : I)
    (hi : A i i = 1) (hk : A k k = 1) (hz : A i k = 0)
    (hs : 0 < ∑ j, hb.1.eigenvalues j ^ 2)
    (hu : ∀ j, |hb.1.eigenvalues j / √(∑ l, hb.1.eigenvalues l ^ 2)| ≤ K)
    (x : ℝ) :
    |μ.real {ω | (∑ j, X ω j i * X ω j k) / d ≤
      x * √((∑ j, hb.1.eigenvalues j ^ 2) / (d : ℝ) ^ 2)} - cdf (gaussianReal 0 1) x| ≤
      C * (64 * K) := by
  have hd := weight_dim_pos hs
  have hv : 0 < (∑ j, hb.1.eigenvalues j ^ 2) / (d : ℝ) ^ 2 := by positivity
  simpa [div_self hv.ne'] using h.null_gram_cdf_error hb hB hC i k hi hk hz hs hu hv
    zero_lt_one le_rfl (div_self hv.ne').symm.le x
