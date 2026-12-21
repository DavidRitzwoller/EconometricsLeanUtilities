import ELU.Probability.Distributions.FiniteMixture

open ELU MeasureTheory

-- A fair binary label and two arbitrary component measures.
example {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω) {f : Ω → ℝ}
    (hμ : Integrable f μ) (hν : Integrable f ν) :
    (∫ y, f y ∂finiteMixture (uniformLabels (Fin 2)) (fun i ↦ if i = 0 then μ else ν)) =
    ((∫ y, f y ∂μ) + ∫ y, f y ∂ν) / 2 := by
  have hh (i : Fin 2) : Integrable f (if i = 0 then μ else ν) := by
    split <;> assumption
  rw [integral_uniformMixture hh, Fintype.expect_eq_sum_div_card]
  simp [Fin.sum_univ_two]
