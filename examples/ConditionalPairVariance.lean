import ELU.Probability.Conditional.ConditionalEventCovariance
import ELU.Probability.Conditional.ConditionalPairVariance

open ELU MeasureTheory ProbabilityTheory

-- Once the first input is known, screening the second by a fixed event
-- gives its ordinary Bernoulli variance.
example {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E} {Y : Ω → F}
    (hi : IndepFun X Y μ) (hx : Measurable X) (hy : Measurable Y)
    {A : Set F} (ha : MeasurableSet A) :
    let U : Ω → ℝ := (Y ⁻¹' A).indicator 1
    μ[U * U | MeasurableSpace.comap X inferInstance] -
      μ[U | MeasurableSpace.comap X inferInstance] * μ[U | MeasurableSpace.comap X inferInstance]
      =ᵐ[μ] fun _ ↦ μ.real (Y ⁻¹' A) * (1 - μ.real (Y ⁻¹' A)) := by
  let U : Ω → ℝ := (Y ⁻¹' A).indicator 1
  have he : U =ᵐ[μ] fun ω ↦ (1 : ℝ) * (Y ⁻¹' A).indicator 1 ω := by simp [U]
  have ht := conditional_event_covariance (p := fun _ y ↦ y ∈ A) (q := fun _ y ↦ y ∈ A)
    (f := fun _ ↦ 1) (g := fun _ ↦ 1) hi hx hy measurable_const measurable_const
    (memLp_const 1) (memLp_const 1) (ha.preimage measurable_snd) (ha.preimage measurable_snd) he he
  refine ht.trans (.of_forall fun ω ↦ ?_)
  change 1 * 1 * eventCov μ (Y ⁻¹' A) (Y ⁻¹' A) = _
  simp only [eventCov, Set.inter_self, one_mul, mul_sub, mul_one]

-- A known contribution has zero expected conditional variance.
example {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) {F : Unit → Unit → Ω → ℝ} (hf : ∀ i j, MemLp (F i j) 2 μ)
    (he : ∀ i j, μ[F i j | m] = F i j) : μ[Var[pairAverage F; μ | m]] = 0 := by
  simp [mean_condVar_pairAverage hm hf, he]
