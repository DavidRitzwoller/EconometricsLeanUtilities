/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Decision.RelativeRMSE
public import ELU.Literature.TwoPriors.Theorem

/-!
# Relative minimax risk from two separated priors
-/

@[expose] public section
open MeasureTheory Real
open scoped ENNReal
namespace ELU

variable {Θ Ω : Type*} [MeasurableSpace Ω] {P : Θ → Measure Ω}
  [∀ θ, IsProbabilityMeasure (P θ)] {F : Θ → ℝ} {Δ p B : ℝ}

/-- A strict lower bound on the worst probability suffices. It does
not require attainment of the supremum. -/
theorem relativeRMSE_of_testing [Nonempty Θ] (hF : ∀ θ, 0 < F θ ∧ F θ ≤ B)
    (hd : 0 ≤ Δ) (hp : 0 ≤ p) {T : Ω → ℝ} (ht : Measurable T)
    (he : p < testingError P F Δ T) :
    ENNReal.ofReal (Δ * √p / B) ≤ ⨆ θ, relativeRMSE (P θ) T (F θ) := by
  obtain ⟨θ,hθ⟩ := exists_lt_of_lt_ciSup he
  refine le_iSup_of_le θ ?_
  exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity)
    (hF θ).1 (hF θ).2)).trans (relativeRMSE_lower (hF θ).1 hd hp ht hθ.le)

/-- The probability and separation estimates can be proved on a
subfamily, then transferred by `minimaxRMSE_mono`. -/
theorem minimaxRMSE_twoPrior [MeasurableSpace Θ] {π₀ π₁ : Measure Θ}
    [IsProbabilityMeasure π₀] [IsProbabilityMeasure π₁] {ζ α β₀ β₁ : ℝ}
    (hm : ∀ A, MeasurableSet A → Measurable (fun θ ↦ (P θ).real A))
    (hf : Measurable F) (hF : ∀ θ, 0 < F θ ∧ F θ ≤ B)
    (hd : 0 < Δ) (h₀ : 1 - β₀ ≤ π₀.real {θ | F θ ≤ ζ - Δ})
    (h₁ : 1 - β₁ ≤ π₁.real {θ | ζ + Δ ≤ F θ})
    (htv : ∀ A, MeasurableSet A →
        |(∫ θ, (P θ).real A ∂π₁) - ∫ θ, (P θ).real A ∂π₀| ≤ α)
    (hp : 0 ≤ p) (he : p < (1 - α - β₀ - β₁) / 2) :
    ENNReal.ofReal (Δ * √p / B) ≤ minimaxRMSE P F := by
  let : Nonempty Θ := nonempty_of_isProbabilityMeasure π₀
  refine le_iInf fun T ↦ relativeRMSE_of_testing hF hd.le hp T.property ?_
  exact he.trans_le (twoPriorLower Θ Ω P F hm hf π₀ π₁ ζ Δ α β₀ β₁ hd h₀ h₁ htv T.val T.property)

end ELU
