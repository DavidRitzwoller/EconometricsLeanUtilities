import ELU.Asymptotics.StochasticOrder.StochasticMoment

open ELU MeasureTheory Filter Real

-- A second moment bounded by four divided by sample size
-- gives the inverse square root rate on varying spaces.
example {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : ℕ) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : (i : ℕ) → Ω i → ℝ}
    (hi : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) (μ i))
    (hm : ∀ i, 0 < i → (∫ ω, X i ω ^ 2 ∂μ i) ≤ 4 / i) :
    IsBigOp μ atTop X (fun i ↦ 1 / √i) := by
  refine isBigOp_of_second (by norm_num : (0 : ℝ) ≤ 4) ?_ (Eventually.of_forall hi) ?_
  · filter_upwards [eventually_gt_atTop 0] with i hi'
    positivity
  · filter_upwards [eventually_gt_atTop 0] with i hi'
    rw [div_pow, one_pow, sq_sqrt (by positivity), ← mul_div_assoc, mul_one]
    exact hm i hi'
