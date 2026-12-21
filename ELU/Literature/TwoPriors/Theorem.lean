/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module


public import ELU.Literature.TwoPriors.Statement
public import ELU.Asymptotics.ModerateDeviations.SectionBounds
import Mathlib.Tactic.Linarith

/-!
# Tsybakov's two-prior lower bound in total variation
-/

@[expose] public section
open MeasureTheory
namespace ELU

variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
  {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
  {F : Θ → ℝ} {Δ : ℝ} {T : Ω → ℝ}

omit [MeasurableSpace Θ] in
theorem le_testingError (θ : Θ) :
    (P θ).real {y | Δ ≤ |T y - F θ|} ≤ testingError P F Δ T :=
  le_ciSup (f := fun x ↦ (P x).real {y | Δ ≤ |T y - F x|})
    ⟨1, by rintro _ ⟨x,rfl⟩; exact measureReal_le_one⟩ θ

theorem prior_event_integrable (π : Measure Θ) [IsProbabilityMeasure π]
    {A : Set Ω} (hm : Measurable (fun θ ↦ (P θ).real A)) :
    Integrable (fun θ ↦ (P θ).real A) π :=
  (MemLp.of_bound (p := 1) hm.aestronglyMeasurable 1 (.of_forall fun _ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one)).integrable le_rfl

/-- For either hypothesis the exceptional prior mass is added once. -/
theorem prior_test_error {π : Measure Θ} [IsProbabilityMeasure π]
    {A : Set Ω} {G : Set Θ} {β : ℝ}
    (hm : Measurable (fun θ ↦ (P θ).real A))
    (hg : MeasurableSet G) (hp : 1 - β ≤ π.real G)
    (he : ∀ θ ∈ G, A ⊆ {y | Δ ≤ |T y - F θ|}) :
    (∫ θ, (P θ).real A ∂π) ≤ testingError P F Δ T + β := by
  obtain ⟨θ⟩ := nonempty_of_isProbabilityMeasure π
  have h0 : 0 ≤ testingError P F Δ T := measureReal_nonneg.trans (le_testingError θ)
  have ht := (integral_on_good_bounds hg (prior_event_integrable π hm)
    (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩) h0
    (fun x hx ↦ ⟨measureReal_nonneg,
      (measureReal_mono (he x hx)).trans (le_testingError x)⟩)).2
  rw [probReal_compl_eq_one_sub hg] at ht
  linarith

/-- Theorem 2.15(i). The test accepts the upper hypothesis at a tie. -/
theorem twoPriorLower (Θ Ω : Type*) [MeasurableSpace Θ] [MeasurableSpace Ω] :
    TwoPriorLower Θ Ω := by
  intro P hP F hm hf π₀ π₁ hπ₀ hπ₁ ζ Δ α β₀ β₁ _ h₀ h₁ htv T ht
  let A := {y | ζ ≤ T y}
  have ha : MeasurableSet A := measurableSet_le measurable_const ht
  have hu : (∫ θ, (P θ).real A ∂π₀) ≤ testingError P F Δ T + β₀ := by
    apply prior_test_error (hm A ha) (measurableSet_le hf measurable_const) h₀
    intro θ hθ y hy
    change F θ ≤ ζ - Δ at hθ
    change ζ ≤ T y at hy
    exact le_trans (by linarith : Δ ≤ T y - F θ) (le_abs_self _)
  have hv : (∫ θ, (P θ).real Aᶜ ∂π₁) ≤ testingError P F Δ T + β₁ := by
    apply prior_test_error (hm Aᶜ ha.compl) (measurableSet_le measurable_const hf) h₁
    intro θ hθ y hy
    change ζ + Δ ≤ F θ at hθ
    change ¬ ζ ≤ T y at hy
    exact le_trans (by linarith : Δ ≤ -(T y - F θ)) (neg_le_abs _)
  simp only [probReal_compl_eq_one_sub ha] at hv
  rw [integral_sub (integrable_const _) (prior_event_integrable π₁ (hm A ha)),
    integral_const, probReal_univ, one_smul] at hv
  linarith only [hu, hv, (le_abs_self _).trans (htv A ha)]

/-- Equation (2.102) with its infimum over all measurable estimators. -/
theorem minimax_testing {π₀ π₁ : Measure Θ} [IsProbabilityMeasure π₀]
    [IsProbabilityMeasure π₁] {ζ α β₀ β₁ : ℝ}
    (hm : ∀ A, MeasurableSet A → Measurable (fun θ ↦ (P θ).real A)) (hf : Measurable F)
    (hd : 0 < Δ) (h₀ : 1 - β₀ ≤ π₀.real {θ | F θ ≤ ζ - Δ})
    (h₁ : 1 - β₁ ≤ π₁.real {θ | ζ + Δ ≤ F θ})
    (htv : ∀ A, MeasurableSet A →
        |(∫ θ, (P θ).real A ∂π₁) - ∫ θ, (P θ).real A ∂π₀| ≤ α) :
    (1 - α - β₀ - β₁) / 2 ≤
      ⨅ T : {t : Ω → ℝ // Measurable t}, testingError P F Δ T.val := by
  let : Nonempty {t : Ω → ℝ // Measurable t} := ⟨⟨fun _ ↦ 0, measurable_const⟩⟩
  exact le_ciInf fun T ↦ twoPriorLower Θ Ω P F hm hf π₀ π₁ ζ Δ α β₀ β₁ hd h₀ h₁ htv T.val T.property

end ELU
