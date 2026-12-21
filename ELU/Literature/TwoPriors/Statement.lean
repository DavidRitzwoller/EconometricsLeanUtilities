/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module


public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Two fuzzy hypotheses

Tsybakov (2009), Theorem 2.15(i), p. 128, equation (2.102).
The event version gives the bound separately for each estimator.
-/

@[expose] public section
open MeasureTheory
namespace ELU

/-- The worst error probability at separation Δ. The boundary counts as error. -/
noncomputable def testingError {Θ Ω : Type*} [MeasurableSpace Ω] (P : Θ → Measure Ω)
    (F : Θ → ℝ) (Δ : ℝ) (T : Ω → ℝ) : ℝ :=
  ⨆ θ, (P θ).real {y | Δ ≤ |T y - F θ|}

/-- Two separated priors induce data laws differing by at most α on every
measurable event. The center ζ is the midpoint of the separation interval. -/
def TwoPriorLower (Θ Ω : Type*) [MeasurableSpace Θ] [MeasurableSpace Ω] : Prop :=
  ∀ (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)] (F : Θ → ℝ),
    (∀ A, MeasurableSet A → Measurable (fun θ ↦ (P θ).real A)) → Measurable F →
    ∀ (π₀ π₁ : Measure Θ) [IsProbabilityMeasure π₀] [IsProbabilityMeasure π₁]
      (ζ Δ α β₀ β₁ : ℝ), 0 < Δ →
      1 - β₀ ≤ π₀.real {θ | F θ ≤ ζ - Δ} →
      1 - β₁ ≤ π₁.real {θ | ζ + Δ ≤ F θ} →
      (∀ A, MeasurableSet A →
        |(∫ θ, (P θ).real A ∂π₁) - ∫ θ, (P θ).real A ∂π₀| ≤ α) →
      ∀ T : Ω → ℝ, Measurable T → (1 - α - β₀ - β₁) / 2 ≤ testingError P F Δ T

end ELU
