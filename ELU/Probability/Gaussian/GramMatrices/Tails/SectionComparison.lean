/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Asymptotics.ModerateDeviations.SectionBounds

/-!
# Comparing two event probabilities by sections
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
namespace ELU

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E} {Y : Ω → F}

/-- An affine bound on sections, with an arbitrary exceptional set of first inputs. -/
theorem indep_section_affine (hx : AEMeasurable X μ) (hy : AEMeasurable Y μ)
    (hi : IndepFun X Y μ) (p r : E × F → Prop)
    (hp : MeasurableSet {z | p z}) (hr : MeasurableSet {z | r z})
    {S : Set E} (hs : MeasurableSet S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x ∉ S, μ.real {ω | p (x, Y ω)} ≤ a * μ.real {ω | r (x, Y ω)} + b) :
    μ.real {ω | p (X ω, Y ω)} ≤
      a * μ.real {ω | r (X ω, Y ω)} + b + μ.real (X ⁻¹' S) := by
  have := (Measure.isProbabilityMeasure_map_iff hx).mpr inferInstance
  obtain ⟨ip,ep⟩ := indep_section_integral hx hy hi p hp
  obtain ⟨ir,er⟩ := indep_section_integral hx hy hi r hr
  have es : μ.real (X ⁻¹' S) = ∫ x, S.indicator (1 : E → ℝ) x ∂μ.map X := by
    rw [integral_indicator_one hs, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hx hs]
  have is' : Integrable (S.indicator (1 : E → ℝ)) (μ.map X) :=
    (integrable_const (1 : ℝ)).indicator hs
  have eb : b = ∫ _ : E, b ∂μ.map X := by rw [integral_const, probReal_univ, one_smul]
  have iab : Integrable (fun x ↦ a * μ.real {ω | r (x, Y ω)} + b) (μ.map X) :=
    (ir.const_mul a).add (integrable_const b)
  rw [ep, er, es, ← integral_const_mul, eb, ← integral_add (ir.const_mul a) (integrable_const b),
    ← integral_add iab is']
  refine integral_mono ip (((ir.const_mul a).add (integrable_const b)).add is') ?_
  intro x
  dsimp only
  by_cases hxs : x ∈ S
  · rw [indicator_of_mem hxs, Pi.one_apply]
    exact measureReal_le_one.trans (le_add_of_nonneg_left (add_nonneg
      (mul_nonneg ha measureReal_nonneg) hb))
  rw [indicator_of_notMem hxs, add_zero]
  exact h x hxs

end ELU
