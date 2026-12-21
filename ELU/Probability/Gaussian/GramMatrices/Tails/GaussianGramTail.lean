/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.GramMatrices.GaussianGramLaw
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Closed absolute tails of weighted Gaussian Gram entries
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Finset
namespace ELU

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}

/-- The reference tail as a function of scale and correlation. -/
noncomputable def gaussianGramTail (w : Fin d → ℝ) (δ a r : ℝ) : ℝ :=
  (Measure.pi (fun _ : Fin d ↦ standardPair)).real {z | δ ≤ |gaussianGram w a r z|}

theorem gaussianGramTail_range (w : Fin d → ℝ) (δ a r : ℝ) :
    gaussianGramTail w δ a r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

theorem measurable_gaussianGramTail (w : Fin d → ℝ) (δ : ℝ) :
    Measurable (fun x : ℝ × ℝ ↦ gaussianGramTail w δ x.1 x.2) := by
  have hs : MeasurableSet {t : (ℝ × ℝ) × (Fin d → ℝ × ℝ) |
      δ ≤ |gaussianGram w t.1.1 t.1.2 t.2|} :=
    measurableSet_le measurable_const (measurable_gaussianGram w).norm
  exact (measurable_measure_prodMk_left
    (ν := Measure.pi (fun _ : Fin d ↦ standardPair)) hs).ennreal_toReal

/-- The equality includes the boundary at the threshold, even at zero. -/
theorem GaussianArray.gram_tail [Finite I] {G : Ω → Fin d → I → ℝ}
    {A : Matrix I I ℝ} (h : GaussianArray μ G A 1) (w : Fin d → ℝ)
    (i k : I) (δ : ℝ) :
    let a := √(A i i * A k k)
    μ.real {ω | δ ≤ |(∑ j, w j * (G ω j i * G ω j k)) / d|} =
      gaussianGramTail w δ a (A i k / a) := by
  have hs : MeasurableSet {x : ℝ | δ ≤ |x|} :=
    measurableSet_le measurable_const measurable_id.norm
  exact congrArg ENNReal.toReal ((h.gram_identDistrib w i k).measure_mem_eq hs)

end ELU
