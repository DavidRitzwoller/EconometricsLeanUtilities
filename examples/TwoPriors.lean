import ELU.Literature.TwoPriors.Theorem

open MeasureTheory ELU

example (Θ Ω : Type*) [MeasurableSpace Θ] [MeasurableSpace Ω] : TwoPriorLower Θ Ω :=
  twoPriorLower Θ Ω

-- With the same data law at both endpoints the worst probability of
-- error at distance one is at least one half for every measurable rule.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    1 / 2 ≤ ⨅ T : {t : Ω → ℝ // Measurable t}, testingError
      (fun _ : ℝ ↦ μ) id 1 T.val := by
  have h0 : 1 - (0 : ℝ) ≤ (Measure.dirac (-1 : ℝ)).real {x | id x ≤ 0 - 1} := by
    simp [measureReal_def]
  have h1 : 1 - (0 : ℝ) ≤ (Measure.dirac (1 : ℝ)).real {x | 0 + 1 ≤ id x} := by
    simp [measureReal_def]
  have ht := minimax_testing (P := fun _ : ℝ ↦ μ) (α := 0)
    (fun _ _ ↦ measurable_const) measurable_id zero_lt_one h0 h1 (by intros; simp)
  simpa using ht
