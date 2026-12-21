import ELU.Probability.Gaussian.GramMatrices.Comparison.GaussianGramApproximation
import ELU.Probability.Gaussian.Arrays.GaussianProduct

open ELU MeasureTheory ProbabilityTheory Real Finset

-- The mean of d squared standard normals has mean one and variance
-- 2/d. Equal weights give a uniform bound of order 1/√d for all d > 0.
example : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 0 < d → ∀ δ : ℝ,
    |(Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)).real
        {ω | δ ≤ |(∑ j, ω j ^ 2) / d|} -
      (gaussianReal 1 (2 / (d : ℝ)).toNNReal).real {z | δ ≤ |z|}| ≤ C / √d := by
  obtain ⟨B, hb, hB⟩ := berryEsseen.{0}
  refine ⟨2 * (B * 64), by positivity, ?_⟩
  intro d hd δ
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let P := Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)
  let G := fun (ω : Fin d → ℝ) j (_ : Unit) ↦ ω j
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ 1
  have hg : GaussianArray P G A 1 := by
    let L : (Fin d → ℝ) →L[ℝ] (Fin d → Unit → ℝ) :=
      ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.proj j
    have : IsGaussian P := isGaussian_pi _
    refine ⟨(IsGaussian.hasGaussianLaw_id (μ := P)).map L, ?_, ?_⟩
    · intro j i
      unfold G P
      rw [integral_eval, integral_id_gaussianReal]
    · intro j l i k
      simp [G, P, covariance_standardGaussian_pi, A, Matrix.one_apply]
  have he := hg.gram_tail_error hB hb.le () () (by simp [A]) (by simp [A])
    (w := fun _ ↦ 1) (K := 1 / √d) (by simpa using hd') (by intro j; simp [abs_of_nonneg (sqrt_nonneg _)]) δ
  have hv : (d : ℝ) / d ^ 2 * (1 + 1) = 2 / d := by field_simp; ring
  rw [show 2 * (B * 64) / √d = 2 * (B * (64 * (1 / √d))) by ring]
  simpa [G, P, A, ← sq, div_self hd'.ne', hv] using he
