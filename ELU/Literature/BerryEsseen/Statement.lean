/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

/-!
# Berry–Esseen for independent summands

Feller, volume II, second edition, Chapter XVI, Section 5, Theorem 2.
The target keeps the uniform third-moment rate with an unspecified
absolute constant. The summands need not have a common law.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace ELU

/-- Uniform comparison over probability spaces, row lengths, independent
centered real summands and all closed half-lines. Individual variances
can vanish. The total variance must be strictly positive. -/
def BerryEsseen (C : ℝ) : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : ℕ} (X : Fin m → Ω → ℝ), iIndepFun X μ →
    (∀ i, MemLp (X i) 3 μ) → (∀ i, (∫ ω, X i ω ∂μ) = 0) →
    let v := ∑ i, ∫ ω, X i ω ^ 2 ∂μ
    let r := ∑ i, ∫ ω, |X i ω| ^ 3 ∂μ
    0 < v → ∀ x : ℝ,
      |cdf (μ.map (fun ω ↦ (∑ i, X i ω) / √v)) x - cdf (gaussianReal 0 1) x| ≤
        C * r / (√v) ^ 3

end ELU
