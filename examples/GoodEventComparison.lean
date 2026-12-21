import ELU.Probability.Gaussian.GramMatrices.Comparison.GoodEventComparison
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

open MeasureTheory ELU Set

-- A second moment certificate gives positive mass inside a cutoff.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R : Ω → ℝ} (hm : Measurable R) (hi : Integrable (fun ω ↦ R ω ^ 2) μ)
    (hb : (∫ ω, R ω ^ 2 ∂μ) ≤ 1) :
    1 / 3 ≤ μ.real {ω | R ω ≤ 2} := by
  have he : MeasurableSet {ω | R ω ≤ 2} := measurableSet_le hm measurable_const
  have hh := good_event_comparison ((integrable_const (1 : ℝ)).indicator he) hi
    (fun ω ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ω) zero_le_one zero_le_one
    (le_refl 0) (le_of_eq (integral_indicator_one he)) measureReal_nonneg one_pos
    (by simpa using hb) (fun ω h ↦ by simp [Set.indicator, show R ω ≤ 2 by simpa using h])
  linarith
