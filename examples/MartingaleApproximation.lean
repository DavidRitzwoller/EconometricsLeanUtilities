module

import ELU.Probability.MartingaleApproximation

open ELU MeasureTheory ProbabilityTheory

-- Exact Gaussian sections for every row, even with varying information spaces.
example {A L : ℕ → Type*} [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSpace (L n)]
    (μ : (n : ℕ) → Measure (A n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Z : (n : ℕ) → A n → L n) (U : (n : ℕ) → A n → ℝ)
    (hZ : ∀ n, Measurable (Z n)) (hU : ∀ n, Measurable (U n))
    (hi : ∀ n, IndepFun (Z n) (U n) (μ n))
    (hl : ∀ n, (μ n).map (U n) = gaussianReal 0 1) :
    ArrayConditionalGaussianApproximation μ U Z := by
  refine array_gaussian_of_sections μ (f := fun _ ↦ Prod.snd) hZ hU hi
    (fun _ ↦ measurable_snd) (fun _ _ ↦ Set.univ) ?_ ?_
  · intro ε _
    simp
  · intro ε h
    exact Filter.Eventually.of_forall fun n _ _ _ ↦ by simpa [hl n] using h.le
