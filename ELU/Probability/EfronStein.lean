/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Replacement
public import ELU.Probability.ConditionalVariance
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrated conditional Efron–Stein inequality

Observe the unchanged coordinates, then replace the others independently.
No regular conditional law or pointwise choice of conditional moments is needed.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset
namespace ELU

variable {ι E Ω : Type*} [Finite ι] [DecidableEq ι] [MeasurableSpace E]
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → E} {f : (ι → E) → ℝ}

/-- A conditionally centered response is orthogonal to its resampled copy
when the conditioning information reveals every unchanged coordinate. -/
theorem resample_orthogonal (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hf : Measurable f) (h2 : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 μ)
    (s : Finset ι) (hle : m ≤ mΩ)
    (hobs : ∀ i, i ∉ s → Measurable[m] (X i))
    (hz : μ[fun ω ↦ f (fun i ↦ X i ω) | m] =ᵐ[μ] fun _ ↦ 0) :
    (∫ p, f (fun i ↦ X i p.1) * f (resample X s p) ∂μ.prod μ) = 0 := by
  let Y := fun ω ↦ f (fun i ↦ X i ω)
  have h : Integrable (fun p ↦ Y p.1 * f (resample X s p)) (μ.prod μ) :=
    (h2.comp_measurePreserving measurePreserving_fst).integrable_mul (resample_memLp hm hi hf h2 s)
  rw [integral_prod_symm _ h]
  apply integral_eq_zero_of_ae
  filter_upwards [h.prod_left_ae] with y hy
  let G := fun x ↦ f (resample X s (x,y))
  have hg : Measurable[m] G := by
    apply hf.comp
    let _ := m
    apply Measurable.of_eval
    intro i
    by_cases hh : i ∈ s
    · simp only [resample, replaceBlock, ite_eq_left hh]
      exact measurable_const
    · simp only [resample, replaceBlock, ite_eq_right hh]
      exact hobs i hh
  have hp : μ[Y * G | m] =ᵐ[μ] μ[Y | m] * G :=
    condExp_mul_of_stronglyMeasurable_right hg.stronglyMeasurable hy (h2.integrable one_le_two)
  change (∫ x, (Y * G) x ∂μ) = 0
  rw [← integral_condExp hle, integral_congr_ae hp]
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with x hx
  exact (congrArg (· * G x) hx).trans (zero_mul _)

/-- Replacing all unobserved coordinates gives twice the residual energy. -/
theorem replacementEnergy_centered (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hf : Measurable f) (h2 : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 μ)
    (s : Finset ι) (hle : m ≤ mΩ)
    (hobs : ∀ i, i ∉ s → Measurable[m] (X i))
    (hz : μ[fun ω ↦ f (fun i ↦ X i ω) | m] =ᵐ[μ] fun _ ↦ 0) :
    replacementEnergy μ X f ∅ s = 2 * ∫ ω, f (fun i ↦ X i ω) ^ 2 ∂μ := by
  have he (p : Ω × Ω) : resample X ∅ p = fun i ↦ X i p.1 := by
    funext i
    simp [resample, replaceBlock]
  have eq (t : Finset ι) : (∫ p, f (resample X t p) ^ 2 ∂μ.prod μ) =
      ∫ ω, f (fun i ↦ X i ω) ^ 2 ∂μ := by
    have hp := resample_law hm hi t
    have hg : AEStronglyMeasurable (fun x ↦ f x ^ 2) (μ.map (fun ω i ↦ X i ω)) :=
      (hf.pow_const 2).aestronglyMeasurable
    rw [← integral_map (Measurable.of_eval hm).aemeasurable hg, ← hp.map_eq,
      integral_map hp.measurable.aemeasurable (hf.pow_const 2).aestronglyMeasurable]
  have hc := resample_orthogonal hm hi hf h2 s hle hobs hz
  have ha := resample_memLp hm hi hf h2 ∅
  have hb := resample_memLp hm hi hf h2 s
  have alg (a b : ℝ) : (a - b)^2 = a^2 + b^2 - 2 * (a*b) := by ring
  unfold replacementEnergy
  simp only [alg]
  erw [integral_sub (ha.integrable_sq.add hb.integrable_sq) ((ha.integrable_mul hb).const_mul 2),
    integral_add ha.integrable_sq hb.integrable_sq, integral_const_mul, eq ∅, eq s]
  simp only [Pi.mul_apply, he, hc]
  ring

/-- Expected conditional variance is bounded by half the sum of the single
replacement energies. T records the coordinates outside s. -/
theorem efronStein_conditional {B : Type*} [MeasurableSpace B]
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hf : Measurable f) (h2 : MemLp (fun ω ↦ f (fun i ↦ X i ω)) 2 μ)
    (s : Finset ι) (T : (ι → E) → B) (hT : Measurable T)
    (hfix : ∀ i ∈ s, ∀ x y, T (replaceBlock {i} x y) = T x)
    (hobs : ∀ i, i ∉ s →
      Measurable[MeasurableSpace.comap (fun ω ↦ T (fun j ↦ X j ω)) inferInstance] (X i)) :
    let Y := fun ω ↦ f (fun i ↦ X i ω)
    let Z := fun ω ↦ T (fun i ↦ X i ω)
    (∫ ω, (Y ω - μ[Y | MeasurableSpace.comap Z inferInstance] ω) ^ 2 ∂μ) ≤
      (∑ i ∈ s, replacementEnergy μ X f ∅ {i}) / 2 := by
  intro Y Z
  let info := MeasurableSpace.comap Z inferInstance
  let _ := mΩ
  have hle : info ≤ mΩ := (hT.comp (Measurable.of_eval hm)).comap_le
  obtain ⟨g, hg, he⟩ := (stronglyMeasurable_condExp :
    StronglyMeasurable[MeasurableSpace.comap Z inferInstance] (μ[Y | info]))
      |>.exists_eq_measurable_comp
  let F := fun x ↦ f x - g (T x)
  have hF : Measurable F := hf.sub (hg.measurable.comp hT)
  have hr : (fun ω ↦ F (fun i ↦ X i ω)) = Y - μ[Y | info] := by rw [he]; rfl
  have hR : MemLp (fun ω ↦ F (fun i ↦ X i ω)) 2 μ := by
    rw [hr]
    exact h2.sub (h2.condExp one_le_two)
  have hz : μ[fun ω ↦ F (fun i ↦ X i ω) | info] =ᵐ[μ] fun _ ↦ 0 := by
    rw [hr]
    exact condexp_sub_condexp hle Y (h2.integrable one_le_two)
  have h := replacementEnergy_le_sum hm hi hF hR s
  rw [replacementEnergy_centered hm hi hF hR s hle hobs hz] at h
  have eq (i) (hi' : i ∈ s) :
      replacementEnergy μ X F ∅ {i} = replacementEnergy μ X f ∅ {i} := by
    apply integral_congr_ae
    filter_upwards with p
    have he0 : resample X ∅ p = fun j ↦ X j p.1 := by
      funext j
      simp [resample, replaceBlock]
    rw [he0]
    simp only [F, resample, hfix i hi', sub_sub_sub_cancel_right]
  rw [sum_congr rfl eq] at h
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [mul_comm]
  change 2 * (∫ ω, ((Y - μ[Y | info]) ω) ^ 2 ∂μ) ≤ _
  rw [← hr]
  exact h

end ELU
