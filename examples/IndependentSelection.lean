import ELU.Probability.Conditional.ArrayProducts

open ELU MeasureTheory ProbabilityTheory

-- Compare screening by the sum of two measurements to screening by
-- the second alone. The first rule depends on the response.
example (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (μ.prod ν)) (a : ℝ) :
    let t := {p : ℝ × ℝ | a ≤ p.1 + p.2}
    let r := {p : ℝ × ℝ | a ≤ p.2}
    (∫ p, t.indicator (fun z ↦ z.1 ^ 2) p ∂μ.prod ν) =
      (∫ p, p.1 ^ 2 ∂μ.prod ν) * (μ.prod ν).real r +
        ∫ p, p.1 ^ 2 * (t.indicator 1 p - r.indicator 1 p) ∂μ.prod ν := by
  have hi : IndepFun Prod.fst Prod.snd (μ.prod ν) := indepFun_prod measurable_id measurable_id
  exact integral_selection_replacement hi measurable_fst.aemeasurable measurable_snd
    (f := fun x ↦ x ^ 2) (by fun_prop) (measurableSet_Ici (a := a)) h
    (measurableSet_le measurable_const (measurable_fst.add measurable_snd))

-- Truncation of a single centered Gaussian entry at a fixed level.
-- Compare with retaining every observation, including zero values.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Fin 2 → Fin 3 → ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (h : GaussianArray μ X A B)
    (hm : Measurable X) (a : ℝ) :
    let t := {ω | a ≤ |X ω 0 1|}
    (∫ ω, t.indicator (fun w ↦ X w 0 1 ^ 2) ω ∂μ) =
      A 1 1 * B 0 0 + ∫ ω, X ω 0 1 ^ 2 * (t.indicator 1 ω - 1) ∂μ := by
  have := h.joint.isProbabilityMeasure
  have ht : MeasurableSet {ω | a ≤ |X ω 0 1|} :=
    measurableSet_le measurable_const (by fun_prop)
  simpa only [sq, Set.preimage_univ, probReal_univ, mul_one, Set.indicator_univ, Pi.one_apply]
    using h.selected_product 0 1 1 (indepFun_const_right _ (0 : ℝ))
      measurable_const MeasurableSet.univ ht
