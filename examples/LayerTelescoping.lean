import ELU.Probability.Resampling.LayerTelescoping

open ELU Finset MeasureTheory
open scoped BigOperators

-- If a fair binary label masks the change of each coordinate,
-- the two product laws have the same averaged statistic.
example {J S : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite S] (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : (J → S) → (J → Bool) → ℝ)
    (h : ∀ i u v, (𝔼 e, ∫ x, f (Function.update u i x) (Function.update v i e) ∂ν) =
      (𝔼 e, ∫ x, f (Function.update u i x) (Function.update v i e) ∂μ)) :
    (∫ u, 𝔼 v, f u v ∂Measure.pi (fun _ ↦ ν)) =
    ∫ u, 𝔼 v, f u v ∂Measure.pi (fun _ ↦ μ) := by
  simpa [sub_eq_zero] using layer_telescoping μ ν f (a := 0) (fun i u v ↦ by rw [h]; simp)
