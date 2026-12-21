import ELU.Probability.Gaussian.Chaos.WickSeries

open ELU MeasureTheory

-- Identification from normalized exponential moments, with no
-- density assumption on the alternative probability law.
example {I : Type*} [Fintype I] {Q : Measure (I → ℝ)} [IsProbabilityMeasure Q]
    (h : ∀ t, (∫ x, wickExp t x ∂Q) = 1) {E : Set (I → ℝ)} (he : MeasurableSet E) :
    Q.real E = (whiteGaussian I).real E := by
  have hm := wick_memLp_of_transform (μ := Q) (fun t ↦ by rw [h]; norm_num)
  have hb := wick_series_event wickExp_memLp hm (fun _ ↦ 0) (r := 0)
    (fun t ↦ by simp [h, wickExp_integral, hasSum_zero])
    (fun y a ha ↦ by
      have heq : a = 0 := ha.unique (by simp)
      simp [heq]) le_rfl he
  simpa [sub_eq_zero] using hb
