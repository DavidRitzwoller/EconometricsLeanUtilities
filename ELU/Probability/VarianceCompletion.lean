/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.MartingaleFourth
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Completing predictable variation with one independent fair sign -/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
namespace ELU

variable {Ω : Type*} {F : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Condition on the first coordinate's history by integrating out the extra coordinate. -/
theorem condExp_first_history {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsProbabilityMeasure ν] (hle : F ≤ m)
    {f : Ω × β → ℝ} (hf : Integrable f (μ.prod ν)) {g : Ω → ℝ} (hg : Integrable g μ)
    (he : ∀ w, (∫ b, f (w, b) ∂ν) = g w) :
    (μ.prod ν)[f | F.comap Prod.fst] =ᵐ[μ.prod ν] (μ[g | F]) ∘ Prod.fst := by
  have hl : F.comap (@Prod.fst Ω β) ≤ (inferInstance : MeasurableSpace (Ω × β)) :=
    (MeasurableSpace.comap_mono hle).trans measurable_fst.comap_le
  have hi : Integrable ((μ[g | F]) ∘ Prod.fst) (μ.prod ν) :=
    integrable_condExp.comp_fst ν
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hl hf (fun _ _ _ ↦ hi.integrableOn) ?_
    (stronglyMeasurable_condExp.comp_measurable
      (measurable_iff_comap_le.mpr le_rfl)).aestronglyMeasurable
  rintro _ ⟨s,hs,rfl⟩ _
  rw [show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set β) by ext; simp,
    setIntegral_prod _ hi.integrableOn,setIntegral_prod _ hf.integrableOn]
  simp only [Function.comp_apply,Measure.restrict_univ,integral_const,probReal_univ,one_smul,he]
  exact setIntegral_condExp hle hg hs

/-- A fresh fair sign multiplies the square root of the variance gap. -/
noncomputable def gapStep (g : Ω → ℝ) (z : Ω × Bool) : ℝ :=
  if z.2 then Real.sqrt (g z.1) else -Real.sqrt (g z.1)

/-- The last increment is centered given the entire original sample.
Its conditional second moment is the gap, including at zero. -/
theorem gapStep_properties {g : Ω → ℝ} (hm : Measurable g) (hp : 0 ≤ᵐ[μ] g)
    (hg : MemLp g 2 μ) :
    let ν := bernoulliMeasure true false (⟨1/2,by constructor <;> norm_num⟩ : Set.Icc (0 : ℝ) 1)
    let ρ := μ.prod ν
    Measurable (gapStep g) ∧ MemLp (gapStep g ^ 2) 2 ρ ∧
    ρ[gapStep g | m.comap Prod.fst] =ᵐ[ρ] (fun _ ↦ 0) ∧
    ρ[gapStep g ^ 2 | m.comap Prod.fst] =ᵐ[ρ] g ∘ Prod.fst ∧
    gapStep g ^ 2 =ᵐ[ρ] g ∘ Prod.fst := by
  intro ν ρ
  have h : Measurable (gapStep g) := by
    unfold gapStep
    exact Measurable.ite (measurable_snd (measurableSet_singleton true))
      (hm.comp measurable_fst).sqrt (hm.comp measurable_fst).sqrt.neg
  have he : gapStep g ^ 2 =ᵐ[ρ] g ∘ Prod.fst := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hp] with z hz
    change 0 ≤ g z.1 at hz
    simp only [Pi.pow_apply,gapStep,Function.comp_apply]
    split <;> simp [Real.sq_sqrt hz]
  have hi := (hg.comp_measurePreserving (μ := ρ) measurePreserving_fst).ae_eq he.symm
  refine ⟨h,hi,?_,?_,he⟩
  · have hx : MemLp (gapStep g) 2 ρ :=
      (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr (hi.integrable one_le_two)
    refine (condExp_first_history le_rfl (hx.integrable one_le_two)
      (integrable_const (0 : ℝ)) ?_).trans ?_
    · intro w
      simp [ν,integral_bernoulliMeasure,gapStep]
      ring
    · rw [condExp_const le_rfl]
      exact EventuallyEq.rfl
  · refine (condExp_congr_ae he).trans ?_
    rw [condExp_of_stronglyMeasurable
      (show m.comap (@Prod.fst Ω Bool) ≤ (inferInstance : MeasurableSpace (Ω × Bool)) from
        measurable_fst.comap_le)
      (hm.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
      ((hg.integrable one_le_two).comp_fst ν)]

end ELU
