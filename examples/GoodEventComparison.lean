import ELU.Probability.GaussianGramReference
import ELU.Probability.GoodEventComparison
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

-- Correlation may fluctuate. Only its second moment and the
-- mean two-sided tail are controlled.
open Real

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} (w : Fin d → ℝ) (δ : ℝ) {r L P : ℝ} {c : Ω → ℝ}
    (hi : Integrable (fun ω ↦ gaussianGramTail w δ 1 (c ω)) μ)
    (hp : (∫ ω, gaussianGramTail w δ 1 (c ω) ∂μ) ≤ P)
    (hr : Integrable (fun ω ↦ |c ω| ^ 2) μ) (hs : 0 < r)
    (hR : (∫ ω, |c ω| ^ 2 ∂μ) ≤ r ^ 2) (hL : 1 ≤ L) (hP : exp (-L) ≤ P)
    (hd : 2 * r ≤ 1 / 2) (ht : 16 * (2 * r) * quadraticLevel d L ≤ 1) :
    gaussianGramTail w δ 1 0 ≤ 3 * P * exp 1 := by
  refine (le_add_of_nonneg_right (exp_pos (-L)).le).trans ?_
  exact gaussianGramTail_reference w δ (a := fun _ ↦ 1) (c := c) (R := fun ω ↦ |c ω|)
    (by simpa only [div_one] using hi) (by simpa only [div_one] using hp)
    hr hs hR hL hP hd ht (fun ω h ↦ by simpa using h)
