/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.ConditionalInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional coverage under a Gaussian approximation

A measurable event is sandwiched between symmetric intervals up to
events of vanishing probability. The radius may vary with the information.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ProbabilityTheory Topology
namespace ELU

/-- Data projections preserve convergence in probability on varying spaces. -/
theorem arrayProbability_map {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (Ξ n)] {μ : (n : ℕ) → Measure (Ω n)}
    {ν : (n : ℕ) → Measure (Ξ n)} {D : (n : ℕ) → Ξ n → Ω n}
    (hd : ∀ n, MeasurePreserving (D n) (ν n) (μ n)) :
    Tendsto (fun x ↦ ⟨x.1,D x.1 x.2⟩) (arrayProbability ν) (arrayProbability μ) := by
  intro S hs
  change Tendsto (fun n ↦ μ n {w | (⟨n,w⟩ : Σ n, Ω n) ∉ S}) atTop (𝓝 0) at hs
  change Tendsto (fun n ↦ ν n {w | (⟨n,D n w⟩ : Σ n, Ω n) ∉ S}) atTop (𝓝 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ ↦ zero_le) fun n ↦ (hd n).measure_preimage_le {w | (⟨n,w⟩ : Σ n, Ω n) ∉ S}

/-- Pull a conditional approximation back to a larger experiment without
enlarging the information. This includes extra simulation randomness. -/
theorem array_conditional_gaussian_map {Ω L Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (L n)] [∀ n, MeasurableSpace (Ξ n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : (n : ℕ) → Measure (Ξ n)} [∀ n, IsProbabilityMeasure (ν n)]
    {X : (n : ℕ) → Ω n → ℝ} {Z : (n : ℕ) → Ω n → L n}
    (hg : ArrayConditionalGaussianApproximation μ X Z)
    {D : (n : ℕ) → Ξ n → Ω n} (hd : ∀ n, MeasurePreserving (D n) (ν n) (μ n)) :
    ArrayConditionalGaussianApproximation ν (fun n ↦ X n ∘ D n) (fun n ↦ Z n ∘ D n) := by
  have hx := hg.measurable_statistic
  have hz := hg.measurable_information
  apply (array_conditional_gaussian_iff_tails _ _ _ (fun n ↦ (hx n).comp (hd n).measurable)
    (fun n ↦ (hz n).comp (hd n).measurable)).mpr
  intro ε he
  have h := (array_conditional_gaussian_iff_tails μ X Z hx hz).mp hg ε he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ zero_le) fun n ↦ (measure_mono_ae ?_).trans ((hd n).measure_preimage_le _)
  have hk := condDistrib_map (ν := ν n) (f := D n) (X := Z n) (Y := X n)
    (hz n).aemeasurable
    (hx n).aemeasurable (hd n).measurable.aemeasurable
  simp only [(hd n).map_eq] at hk
  filter_upwards [ae_of_ae_map ((hz n).comp (hd n).measurable).aemeasurable hk] with w hw
  intro h'
  simp only [Function.comp_apply] at hw
  simp only [mem_preimage,mem_ofPred_eq,kernelCdfDistance,Function.comp_apply] at h' ⊢
  simpa only [hw] using h'

/-- Transfer a conditional CLT to closed intervals under relative perturbations.
The exceptional events may depend on the perturbation tolerance. -/
theorem array_conditional_interval {Ω L : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (L n)] {μ : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : (n : ℕ) → Ω n → ℝ} {Z : (n : ℕ) → Ω n → L n}
    (hg : ArrayConditionalGaussianApproximation μ X Z)
    (T : (n : ℕ) → L n → ℝ) (hm : ∀ n, Measurable (T n)) (ht : ∀ n s, 0 ≤ T n s)
    (A : (n : ℕ) → Set (Ω n)) (ha : ∀ n, MeasurableSet (A n))
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∃ F : (n : ℕ) → Set (Ω n),
      (∀ n, MeasurableSet (F n)) ∧ Tendsto (fun n ↦ μ n (F n)) atTop (𝓝 0) ∧
      (∀ n, {w | |X n w| ≤ (1 - δ) * T n (Z n w)} ⊆ A n ∪ F n) ∧
      (∀ n, A n ⊆ {w | |X n w| ≤ (1 + δ) * T n (Z n w)} ∪ F n)) :
    Tendsto (fun x ↦ ((μ x.1)⟦A x.1 | MeasurableSpace.comap (Z x.1) inferInstance⟧) x.2 -
      (2 * cdf (gaussianReal 0 1) (T x.1 (Z x.1 x.2)) - 1)) (arrayProbability μ) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := min (ε / 10) (1 / 2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨F,hf,hr,hl,hu⟩ := h δ hd hd'
  have hZ := hg.measurable_information
  have hR := array_conditional_rare_events μ Z hZ F hf hr
  have hD := hg.distance_tendsto_zero
  have hdlim := (array_tendsto_zero_iff_filter μ _ hD.aemeasurable).mp hD
  have hrlim := (array_tendsto_zero_iff_filter μ _ hR.aemeasurable).mp hR
  have hb : ∀ᶠ x in arrayProbability μ,
      |((μ x.1)⟦A x.1 | MeasurableSpace.comap (Z x.1) inferInstance⟧) x.2 -
        (2 * cdf (gaussianReal 0 1) (T x.1 (Z x.1 x.2)) - 1)| ≤
      2 * kernelCdfDistance (condDistrib (X x.1) (Z x.1) (μ x.1))
        (gaussianReal 0 1) (Z x.1 x.2) +
        ((μ x.1)⟦F x.1 | MeasurableSpace.comap (Z x.1) inferInstance⟧) x.2 + 4 * δ := by
    apply (eventually_arrayProbability μ).mpr
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n ↦ (ae_iff.mp (conditional_interval_bound (μ n)
      (hg.measurable_statistic n) (hZ n) (hm n) (ht n) (ha n) (hf n) hd hd' (hl n) (hu n))).symm
  filter_upwards [hb,hdlim.eventually (gt_mem_nhds hd),hrlim.eventually (gt_mem_nhds hd)]
    with x hx hd₁ hd₂
  rw [Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt hx (by linarith only [hd₁,hd₂,he,show δ ≤ ε / 10 from min_le_left _ _])

end ELU
