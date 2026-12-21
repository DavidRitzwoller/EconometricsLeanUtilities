/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Conditional.IndependentSelection
public import ELU.Probability.Moments.AllMoments
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Evaluate a statistic at a finite-valued random input

Only the observed values of the input need integrability bounds.
Independence is needed for the integral identity but not for
integrability or existence of moments.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU
variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableSingletonClass F] {μ : Measure Ω} {X : Ω → E} {Y : Ω → F}

omit [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSingletonClass F] in
theorem finite_choice_sum (hy : (Set.range Y).Finite) (f : F → Ω → ℝ) (ω : Ω) :
    f (Y ω) ω = ∑ y ∈ hy.toFinset, (Y ⁻¹' {y}).indicator (f y) ω := by
  classical
  rw [sum_eq_single_of_mem (Y ω) (by simp)]
  · simp
  · intro y _ h
    exact Set.indicator_of_notMem (by simpa using h.symm) _

theorem memLp_finite_choice {p : ENNReal} (hy : (Set.range Y).Finite) (hm : Measurable Y)
    {f : F → Ω → ℝ} (hf : ∀ z, MemLp (f (Y z)) p μ) :
    MemLp (fun ω ↦ f (Y ω) ω) p μ := by
  simp_rw [finite_choice_sum hy f]
  apply memLp_finsetSum
  intro y h
  obtain ⟨z,rfl⟩ := hy.mem_toFinset.mp h
  exact (hf z).indicator (hm (measurableSet_singleton _)).nullMeasurableSet

theorem integrable_finite_choice (hy : (Set.range Y).Finite) (hm : Measurable Y)
    {f : F → Ω → ℝ} (hf : ∀ z, Integrable (f (Y z)) μ) :
    Integrable (fun ω ↦ f (Y ω) ω) μ :=
  memLp_one_iff_integrable.mp (memLp_finite_choice hy hm (f := f)
    fun z ↦ memLp_one_iff_integrable.mpr (hf z))

theorem allMoments_finite_choice (hy : (Set.range Y).Finite) (hm : Measurable Y)
    {f : F → Ω → ℝ} (hf : ∀ z, AllMoments μ (f (Y z))) :
    AllMoments μ (fun ω ↦ f (Y ω) ω) :=
  fun p hp ↦ memLp_finite_choice hy hm (f := f) (fun z ↦ hf z p hp)

/-- Expectation after fixing the finite input and integrating the other
argument against its original marginal distribution. -/
theorem integral_indep_finite_choice [IsProbabilityMeasure μ]
    (hy : (Set.range Y).Finite) (hm : Measurable Y) (hx : AEMeasurable X μ)
    (hi : IndepFun X Y μ) (f : F → E → ℝ) (hf : ∀ y, Measurable (f y))
    (hh : ∀ z, Integrable (fun ω ↦ f (Y z) (X ω)) μ) :
    (∫ ω, f (Y ω) (X ω) ∂μ) = ∫ z, ∫ ω, f (Y z) (X ω) ∂μ ∂μ := by
  let g := fun y ω ↦ f y (X ω)
  let r := fun y (_ : Ω) ↦ ∫ ω, f y (X ω) ∂μ
  have hg (y) (h : y ∈ hy.toFinset) : Integrable ((Y ⁻¹' {y}).indicator (g y)) μ := by
    obtain ⟨z,rfl⟩ := hy.mem_toFinset.mp h
    exact (hh z).indicator (hm (measurableSet_singleton _))
  have hr (y) (_ : y ∈ hy.toFinset) : Integrable ((Y ⁻¹' {y}).indicator (r y)) μ :=
    (integrable_const _).indicator (hm (measurableSet_singleton _))
  change (∫ ω, g (Y ω) ω ∂μ) = ∫ z, r (Y z) z ∂μ
  simp_rw [finite_choice_sum hy g, finite_choice_sum hy r]
  rw [integral_finsetSum _ hg, integral_finsetSum _ hr]
  refine sum_congr rfl fun y _ ↦ ?_
  unfold g r
  rw [integral_indep_selection hi hx hm (hf y) (measurableSet_singleton y),
    integral_indicator_const _ (hm (measurableSet_singleton y)), smul_eq_mul, mul_comm]

end ELU
