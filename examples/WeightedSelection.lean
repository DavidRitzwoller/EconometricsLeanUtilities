import ELU.Probability.Conditional.WeightedSelection
import Mathlib.MeasureTheory.Integral.Prod

open ELU MeasureTheory ProbabilityTheory

-- Weight a change between two thresholds by the first observation.
-- The first rule shifts the threshold by that observation.
example (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Integrable Prod.fst (μ.prod ν)) (t : ℝ) :
    (∫ z, z.1 * ({p : ℝ × ℝ | t ≤ p.1 + p.2}.indicator 1 z -
      {p : ℝ × ℝ | t ≤ p.2}.indicator 1 z) ∂μ.prod ν) =
      ∫ z, z.1 * (ν.real {y | t ≤ z.1 + y} - ν.real {y | t ≤ y}) ∂μ.prod ν := by
  have hi : IndepFun Prod.fst Prod.snd (μ.prod ν) := indepFun_prod measurable_id measurable_id
  have he := integral_weighted_selection_change (p := fun x y ↦ t ≤ x + y)
    (q := fun _ y ↦ t ≤ y) hi measurable_fst measurable_snd measurable_id h
    (measurableSet_le measurable_const (measurable_fst.add measurable_snd))
    (measurableSet_le measurable_const measurable_snd)
  have hp (s : Set ℝ) (hs : MeasurableSet s) :
      (μ.prod ν).real {p | p.2 ∈ s} = ν.real s := by
    have hu := measurePreserving_snd (μ := μ) (ν := ν)
    exact congrArg ENNReal.toReal (hu.measure_preimage hs.nullMeasurableSet)
  refine he.trans (integral_congr_ae (.of_forall fun z ↦ ?_))
  simp only [id_eq]
  exact congrArg (z.1 * ·) (congrArg₂ (· - ·)
    (hp {y | t ≤ z.1 + y} (measurableSet_le measurable_const (measurable_const.add measurable_id)))
    (hp {y | t ≤ y} (measurableSet_le measurable_const measurable_id)))
