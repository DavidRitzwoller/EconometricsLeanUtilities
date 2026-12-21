import ELU.Statistics.Decision.LabelPrior

open ELU MeasureTheory

-- Two independent draws from a finite population. The probability of
-- an event on the draws is unchanged by random labels and extra noise.
example {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (μ : Measure S) (ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s : Set (Fin 2 → S)) (hs : MeasurableSet s) :
    labelPrior (Fin 2) (Fin 3) μ ν {p | p.1.1 ∈ s} = Measure.pi (fun _ ↦ μ) s :=
  (labelPrior_draws μ ν (Fin 2) (Fin 3)).measure_preimage hs.nullMeasurableSet
