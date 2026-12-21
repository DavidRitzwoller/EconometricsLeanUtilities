/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.PairedNoise

/-!
# Conditioning a pair of events on their shared Gaussian array
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Real
namespace ELU

/-- Two events with independent sections have covariance equal to the
covariance of their section probabilities. -/
theorem eventCov_sections {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} {ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {U V : Set (Ω × Z)} {f g : Ω → ℝ} (hu : MeasurableSet U) (hv : MeasurableSet V)
    (hl : ∀ x, ν.real (Prod.mk x ⁻¹' U) = f x)
    (hr : ∀ x, ν.real (Prod.mk x ⁻¹' V) = g x)
    (hi : ∀ x, ν.real (Prod.mk x ⁻¹' (U ∩ V)) = f x * g x) :
    eventCov (μ.prod ν) U V = cov[f, g; μ] := by
  have hm (S : Set (Ω × Z)) (hS : MeasurableSet S) :
      MemLp (fun x ↦ ν.real (Prod.mk x ⁻¹' S)) 2 μ := by
    exact ((secondBound_const (μ := μ) zero_le_one).of_le
      (measurable_measure_prodMk_left (ν := ν) hS).ennreal_toReal
      (fun _ ↦ by rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact measureReal_le_one)).mem
  have hf : MemLp f 2 μ := by rw [← funext hl]; exact hm U hu
  have hg : MemLp g 2 μ := by rw [← funext hr]; exact hm V hv
  rw [eventCov, product_event_integral (hu.inter hv), product_event_integral hu,
    product_event_integral hv, covariance_eq_sub hf hg]
  simp only [hi, hl, hr, Pi.mul_apply]

variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D] [DecidableEq I]
  [DecidableEq J] {A H : Matrix I I ℝ} {B K : Matrix J J ℝ} {R : Matrix I J ℝ}
  {a : ℝ} {E : Set (D → I → ℝ)} {F : Set (D → J → ℝ)}

theorem pairedEventCov_smoothed (h : (pairedCov A B R).PosSemidef)
    (hh : (1 + H).PosSemidef) (hk : (1 + K).PosSemidef) (hs : 0 ≤ a)
    (he : MeasurableSet E) (hf : MeasurableSet F) :
    pairedEventCov (A + a • (1 + H)) (B + a • (1 + K)) R E F =
      pairedFunctional A B R (smoothedEvent a E H) (smoothedEvent a F K) := by
  classical
  have hn := paired_zero_posSemidef hh hk
  have hm := h.add (hn.smul hs)
  rw [pairedCov_add_noise] at hm
  have := centeredArrayLaw_probability D (pairedCov A B R)
  have := centeredArrayLaw_probability D (pairedCov (1 + H) (1 + K) 0)
  let Ω := D → I ⊕ J → ℝ
  have hx : Measurable (fun z : Ω × Ω ↦ z.1 + √a • z.2) := by fun_prop
  rw [(gaussianArray_paired_noise h hh hk hs).pairedEventCov_eq hm he hf, pairedFunctional]
  refine eventCov_sections (hx (measurable_leftArray he)) (hx (measurable_rightArray hf))
    (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)
  · exact (leftArray_law D hn).measureReal_preimage
      (measurableSet_noiseEvent he a (leftArray x)).nullMeasurableSet
  · exact (rightArray_law D hn).measureReal_preimage
      (measurableSet_noiseEvent hf a (rightArray x)).nullMeasurableSet
  · exact paired_zero_probability hh hk (measurableSet_noiseEvent he a (leftArray x))
      (measurableSet_noiseEvent hf a (rightArray x))

end ELU
