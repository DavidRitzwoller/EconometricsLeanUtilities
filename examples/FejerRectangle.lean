import ELU.Analysis.Fourier.RectangleTest

open ELU MeasureTheory

-- Compare observations on different probability spaces. The strict
-- threshold requires no condition on mass at the edge of the square.
example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Y : Ω → ℝ} {U V : Ω' → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hu : Measurable U) (hv : Measurable V) {a E : ℝ} (ha : 0 < a) (he : 0 ≤ E)
    (h : ∀ s t, |cosinePair μ X Y s t - cosinePair ν U V s t| ≤
      E * (1 + s ^ 2)⁻¹ * (1 + t ^ 2)⁻¹) :
    |openSquareProb μ X Y a - openSquareProb ν U V a| ≤ rectangleCost a * E := by
  obtain ⟨χ,_,hb⟩ := rectangle_comparison (g := fun _ _ ↦ 0) ha.le (le_refl 0)
    measurable_const (fun _ _ ↦ by simp)
  have ht := (rectangleTest_cosinePair (μ := μ) hx hy ha).sub
    (rectangleTest_cosinePair (μ := ν) hu hv ha) ha.le
  simpa using hb (z := 0) ht he (by simpa using h)
