/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.PredictableVariance
public import ELU.Probability.ConditionalApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourth-moment martingale normal approximation

Theorem 1.1 in Mourrat (2013), attributed there to Haeusler (1988),
specialized to p = 2. The uniform proof is in ELU.Literature.Haeusler.Theorem.
The constant below is the fifth power of the usual constant.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

/-- The quantitative inequality on a given sample space. Quantification
over the law and row length keeps C uniform, including across sections.
The squared increments belong to L². The power form removes the fifth root. -/
def HaeuslerFourth (Ω : Type*) [MeasurableSpace Ω] (C : ℝ) : Prop :=
  ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (_ : 0 < n)
    (X : Fin n → Ω → ℝ), (∀ i, Measurable (X i)) → (∀ i, MemLp (X i ^ 2) 2 μ) →
    (∀ i, μ[X i | incrementPast X i] =ᵐ[μ] fun _ ↦ 0) →
    0 < incrementVariance μ X → ∀ x : ℝ,
    |cdf (μ.map (fun w ↦ (∑ j, X j w) / Real.sqrt (incrementVariance μ X))) x -
      cdf (gaussianReal 0 1) x| ^ 5 ≤
      C * (incrementFourth μ X + predictableEnergy μ X (incrementPast X)) /
        incrementVariance μ X ^ 2

end ELU
