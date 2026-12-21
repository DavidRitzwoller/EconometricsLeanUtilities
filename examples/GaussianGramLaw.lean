import ELU.Probability.Gaussian.GramMatrices.Tails.GaussianGramTail
import ELU.Probability.Gaussian.Arrays.GaussianVector

open ELU MeasureTheory ProbabilityTheory Finset

-- Perfect correlation reduces the reference law to weighted squares.
example {d : ℕ} (w : Fin d → ℝ) (δ : ℝ) :
    (Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)).real
      {x | δ ≤ |(∑ j, w j * x j ^ 2) / d|} = gaussianGramTail w δ 1 1 := by
  have hg := (gaussianVector_pi (Fin d)).single_column.transpose
  simpa [sq] using hg.gram_tail w () () δ

-- Closed tails retain the atom at zero for a vanishing first marginal.
example {d : ℕ} (w : Fin d → ℝ) (δ r : ℝ) :
    gaussianGramTail w δ 0 r = if δ ≤ 0 then 1 else 0 := by
  by_cases h : δ ≤ 0 <;> simp [gaussianGramTail, gaussianGram, h]
