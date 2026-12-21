import ELU.Asymptotics.StochasticOrder.StochasticOrder
import ELU.Statistics.Selection.MeasurableOptimizer

open ELU MeasureTheory Filter

-- Maximizing one set of random scores and evaluating a second one
-- on the same sample preserves a common stochastic error rate.
example {T Ω : Type*} [MeasurableSpace Ω] (μ : T → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] (l : Filter T)
    (U X : T → Ω → Fin 3 → ℝ) (r : T → ℝ)
    (h : ∀ j, IsBigOp μ l (fun i ω ↦ X i ω j) r) :
    IsBigOp μ l (fun i ω ↦ X i ω (lastMax (U i ω))) r :=
  IsBigOp.select (F := fun j i ω ↦ X i ω j) h (fun i ω ↦ lastMax (U i ω))

-- Products on dependent observations have the product rate.
example {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : ℕ) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : (i : ℕ) → Ω i → ℝ} (h : IsBigOp μ atTop X (fun i ↦ 1 / (i : ℝ))) :
    IsBigOp μ atTop (fun i ω ↦ X i ω ^ 2) (fun i ↦ 1 / (i : ℝ) ^ 2) := by
  simpa only [sq, one_div, mul_inv] using h.mul h
