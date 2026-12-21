/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Distributions.MixtureComparison
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Independent labels and a common auxiliary prior

The parameter comprises a vector of independent draws, a uniform
vector of labels and an independent auxiliary variable.
-/

@[expose] public section
open MeasureTheory Finset
open scoped BigOperators
namespace ELU

abbrev LabelPoint (J S E Ω : Type*) := ((J → S) × (J → E)) × Ω

variable {S E J Ω : Type*} [MeasurableSpace S] [MeasurableSpace E] [MeasurableSpace Ω]
  [Fintype J] [DecidableEq J] [Fintype E] [Nonempty E]

noncomputable def labelPrior (J E : Type*) [Fintype J] [DecidableEq J] [Fintype E]
    [Nonempty E] [MeasurableSpace E] (μ : Measure S) (ν : Measure Ω) :
    Measure (LabelPoint J S E Ω) :=
  ((Measure.pi (fun _ : J ↦ μ)).prod (uniformLabels (J → E)).toMeasure).prod ν

variable (μ : Measure S) (ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem labelPrior_probability (J E : Type*) [Fintype J] [DecidableEq J] [Fintype E]
    [Nonempty E] [MeasurableSpace E] : IsProbabilityMeasure (labelPrior J E μ ν) := by
  unfold labelPrior
  infer_instance

omit [IsProbabilityMeasure μ] in
theorem labelPrior_draws (J E : Type*) [Fintype J] [DecidableEq J] [Fintype E]
    [Nonempty E] [MeasurableSpace E] :
    MeasurePreserving (fun p : LabelPoint J S E Ω ↦ p.1.1)
      (labelPrior J E μ ν) (Measure.pi (fun _ : J ↦ μ)) :=
  (measurePreserving_fst (ν := (uniformLabels (J → E)).toMeasure)).comp
    (measurePreserving_fst (ν := ν))

variable [Finite S] [MeasurableSingletonClass S] [MeasurableSingletonClass E]

theorem labelPrior_integral {f : LabelPoint J S E Ω → ℝ} (hf : Measurable f)
    (hb : ∀ p, |f p| ≤ 1) :
    (∫ p, f p ∂labelPrior J E μ ν) =
      ∫ u, 𝔼 v, ∫ z, f ((u, v), z) ∂ν ∂Measure.pi (fun _ ↦ μ) := by
  have hp := labelPrior_probability μ ν J E
  have hi : Integrable f (labelPrior J E μ ν) :=
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
      (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hb p)
  unfold labelPrior at hi ⊢
  rw [integral_prod _ hi, integral_prod _ Integrable.of_finite]
  simp only [integral_uniformLabels]

theorem labelPrior_compare {f : LabelPoint J S E Ω → ℝ} (hf : Measurable f)
    (hb : ∀ p, |f p| ≤ 1) {g : (J → S) → (J → E) → ℝ} {a : ℝ}
    (h : ∀ u v, |(∫ z, f ((u, v), z) ∂ν) - g u v| ≤ a) :
    |(∫ p, f p ∂labelPrior J E μ ν) - ∫ u, 𝔼 v, g u v ∂Measure.pi (fun _ ↦ μ)| ≤ a := by
  rw [labelPrior_integral μ ν hf hb]
  apply abs_integral_sub_le Integrable.of_finite Integrable.of_finite
  intro u
  rw [← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun v _ ↦ h u v)

end ELU
