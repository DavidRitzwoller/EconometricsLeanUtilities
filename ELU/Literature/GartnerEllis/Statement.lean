/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Asymptotics.ModerateDeviations.ScaledCgf

/-!
# Quadratic half-line case of the Gärtner–Ellis theorem

Dembo and Zeitouni (2010), Theorem 2.3.6(c), with Remark (a) on
general speeds. The limiting cumulant is finite and differentiable on
the entire real line and its convex conjugate is the same quadratic.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology
namespace ELU

/-- The quadratic log moment limit implies the exact logarithmic tail rate
for both unit half-lines. Eventual positivity makes the real logs faithful. -/
def QuadraticGartnerEllis (T : Type*) (Ω : T → Type*) [∀ i, MeasurableSpace (Ω i)] : Prop :=
  ∀ (l : Filter T) (μ : (i : T) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (X : (i : T) → Ω i → ℝ) (v : T → ℝ),
    (∀ i, Measurable (X i)) → ScaledCgf l μ X v (fun t ↦ t ^ 2 / 2) →
    (∀ᶠ i in l, 0 < (μ i).real {ω | 1 ≤ X i ω} ∧ 0 < (μ i).real {ω | X i ω ≤ -1}) ∧
    Tendsto (fun i ↦ log ((μ i).real {ω | 1 ≤ X i ω}) / v i) l (𝓝 (-(1 / 2))) ∧
    Tendsto (fun i ↦ log ((μ i).real {ω | X i ω ≤ -1}) / v i) l (𝓝 (-(1 / 2)))

end ELU
