import ELU.Probability.Conditional.ConditionalCrossing
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory ELU
open scoped symmDiff

-- If either pair of selections rarely disagrees, the covariance of
-- the two changes is small. No independence assumption is used.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s t u v : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hu : MeasurableSet u) (hv : MeasurableSet v) :
    |cov[s.indicator (fun _ ↦ (1 : ℝ)) - t.indicator (fun _ ↦ (1 : ℝ)),
      u.indicator (fun _ ↦ (1 : ℝ)) - v.indicator (fun _ ↦ (1 : ℝ)); μ]| ≤
      4 * min (μ.real (s ∆ t)) (μ.real (u ∆ v)) := by
  rw [← eventDifferenceCov_indicator hs ht hu hv, mul_min_of_nonneg _ _ (by norm_num)]
  refine le_min (eventDifferenceCov_le μ hs ht hu hv) ?_
  rw [eventDifferenceCov_comm]
  exact eventDifferenceCov_le μ hu hv hs ht

-- A conditional mean error of size a and conditional variance cost b².
example {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hm : m ≤ m₀) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    {a b : ℝ} (ha : lpNorm (μ[X | m] - μ[Y | m]) 2 μ ≤ a)
    (hb : μ[Var[X - Y; μ | m]] ≤ b ^ 2) :
    (∫ ω, (X ω - Y ω) ^ 2 ∂μ) ≤ a ^ 2 + b ^ 2 := by
  rw [integral_sq_sub_conditional hm hx hy]
  exact add_le_add (pow_le_pow_left₀ lpNorm_nonneg ha 2) hb
