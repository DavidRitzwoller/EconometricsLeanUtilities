/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module


public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Pinsker for an integrable log likelihood ratio

Tsybakov (2009), page 88, Lemma 2.5(i), in the event formulation.
-/

@[expose] public section
open MeasureTheory Real
namespace ELU

/-- The second law has density exp L relative to the first law.
The divergence in this direction is the second law's mean of L. -/
def ExponentialPinsker (Ω : Type*) [MeasurableSpace Ω] : Prop :=
  ∀ (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (L : Ω → ℝ), Measurable L → Integrable L ν →
      ν = μ.withDensity (fun ω ↦ ENNReal.ofReal (exp (L ω))) →
        ∀ A : Set Ω, MeasurableSet A →
          |ν.real A - μ.real A| ≤ √((∫ ω, L ω ∂ν) / 2)

end ELU
