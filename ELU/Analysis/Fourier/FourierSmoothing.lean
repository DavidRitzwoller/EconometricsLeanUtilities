/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Fourier.FejerComparison
import Mathlib.Tactic.Positivity

/-!
# Fourier smoothing for Gaussian approximation

The cutoff is free. Only a first absolute moment and a majorant on
the bounded positive frequency interval are needed. The proof follows
the smoothing argument in Feller, volume II, XVI.3.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
namespace ELU

/-- An integrable, nonnegative majorant of the characteristic function
difference divided by frequency gives a uniform CDF comparison. The
constant is universal, independent of the cutoff and the input law. -/
theorem gaussian_fourier_smoothing :
    ∃ a : ℝ, 0 < a ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      Integrable id μ → ∀ {T : ℝ}, 0 < T → ∀ {g : ℝ → ℝ}, Integrable g →
      (∀ t, 0 ≤ g t) → (∀ t ∈ Ioc 0 T,
        ‖charFun μ t - charFun (gaussianReal 0 1) t‖ ≤ t * g t) →
      ∀ x : ℝ, |cdf μ x - cdf (gaussianReal 0 1) x| ≤
        2 * ((∫ t, g t) / fejerMass) + 16 * (a / T) := by
  have := fejerLaw_probability
  obtain ⟨a, ha, hp⟩ := exists_quarter_tail fejerLaw
  refine ⟨a, ha, ?_⟩
  intro μ _ hi T ht g hg hn h x
  have hf : Measurable (fun y ↦ y / T) := measurable_id.div_const _
  have : IsProbabilityMeasure (fejerLaw.map (fun y ↦ y / T)) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hj : Integrable id (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
  exact gaussian_remove_noise_of_tail μ _ (div_pos ha ht)
    (scaled_quarter_tail fejerLaw ha hp ht)
    (fejer_cdf_error μ _ hi hj ht hg hn h) x

end ELU
