/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.Linarith

/-!
# Conditional-law feasibility

For a real-valued Markov kernel, the all-real CDF supremum equals the countable
rational-threshold supremum and is measurable. CDF expressions are total for all
reference measures; they represent the usual distribution distance when the
reference measure is a probability measure. The conditional-distribution application
uses standard Borel structure only on the real outcome space; the latent-state
space is arbitrary measurable. No conditional Gaussian approximation is proved here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory Topology ProbabilityTheory

namespace ELU

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]

/-- The supremum of absolute CDF differences over rational thresholds. -/
noncomputable def rationalKernelCdfDistance (κ : Kernel S ℝ) (ν : Measure ℝ) (s : S) : ℝ :=
  ⨆ q : ℚ, |cdf (κ s) (q : ℝ) - cdf ν (q : ℝ)|

/-- Evaluating a Markov kernel's CDF at a fixed threshold is measurable in its input. -/
theorem measurable_kernel_cdf (κ : Kernel S ℝ) [IsMarkovKernel κ] (x : ℝ) :
    Measurable (fun s ↦ cdf (κ s) x) := by
  simp_rw [cdf_eq_real]
  exact (κ.measurable_coe measurableSet_Iic).ennreal_toReal

/-- Countably many measurable CDF evaluations give a measurable distance. -/
theorem measurable_rationalKernelCdfDistance (κ : Kernel S ℝ) [IsMarkovKernel κ]
    (ν : Measure ℝ) : Measurable (rationalKernelCdfDistance κ ν) := by
  apply Measurable.iSup
  intro q
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using
    ((measurable_kernel_cdf κ (q : ℝ)).sub
      (measurable_const (a := cdf ν (q : ℝ)))).norm

/-- Each absolute difference of CDF values is at most one. -/
theorem abs_cdf_sub_cdf_le_one (μ ν : Measure ℝ) (x : ℝ) :
    |cdf μ x - cdf ν x| ≤ 1 := by
  have hm0 := cdf_nonneg μ x
  have hm1 := cdf_le_one μ x
  have hn0 := cdf_nonneg ν x
  have hn1 := cdf_le_one ν x
  rw [abs_le]
  constructor <;> linarith

/-- The countable CDF distance is bounded between zero and one. -/
theorem rationalKernelCdfDistance_mem_unitInterval (κ : Kernel S ℝ) (ν : Measure ℝ) (s : S) :
    0 ≤ rationalKernelCdfDistance κ ν s ∧ rationalKernelCdfDistance κ ν s ≤ 1 := by
  have hb : BddAbove (range (fun q : ℚ ↦ |cdf (κ s) (q : ℝ) - cdf ν (q : ℝ)|)) :=
    ⟨1, by rintro _ ⟨q, rfl⟩; exact abs_cdf_sub_cdf_le_one _ _ _⟩
  constructor
  · exact (abs_nonneg _).trans (le_ciSup hb (0 : ℚ))
  · exact ciSup_le fun q ↦ abs_cdf_sub_cdf_le_one _ _ _

/-- The supremum of absolute CDF differences over all real thresholds. -/
noncomputable def kernelCdfDistance (κ : Kernel S ℝ) (ν : Measure ℝ) (s : S) : ℝ :=
  ⨆ x : ℝ, |cdf (κ s) x - cdf ν x|

/-- Right continuity makes rational thresholds sufficient for the full real
supremum, including when the conditional law has atoms. -/
theorem kernelCdfDistance_eq_rational (κ : Kernel S ℝ) (ν : Measure ℝ) (s : S) :
    kernelCdfDistance κ ν s = rationalKernelCdfDistance κ ν s := by
  have hbQ : BddAbove (range (fun q : ℚ ↦ |cdf (κ s) (q : ℝ) - cdf ν (q : ℝ)|)) :=
    ⟨1, by rintro _ ⟨q, rfl⟩; exact abs_cdf_sub_cdf_le_one _ _ _⟩
  have hbR : BddAbove (range (fun x : ℝ ↦ |cdf (κ s) x - cdf ν x|)) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; exact abs_cdf_sub_cdf_le_one _ _ _⟩
  apply le_antisymm
  · apply ciSup_le
    intro x
    have hx : x ∈ closure (Ioi x ∩ range ((↑) : ℚ → ℝ)) := by
      have h := closure_mono (Rat.denseRange_cast.open_subset_closure_inter
        (isOpen_Ioi (a := x)))
      have hx' : x ∈ closure (Ioi x) := by simp
      simpa only [closure_closure] using h hx'
    have hc : ContinuousWithinAt (fun z : ℝ ↦ |cdf (κ s) z - cdf ν z|)
        (Ioi x ∩ range ((↑) : ℚ → ℝ)) x := by
      have hc' := ((cdf (κ s)).right_continuous x).sub ((cdf ν).right_continuous x)
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        hc'.norm.mono (show Ioi x ∩ range ((↑) : ℚ → ℝ) ⊆ Ici x from
          fun _ hz ↦ le_of_lt hz.1)
    apply ContinuousWithinAt.closure_le hx hc continuousWithinAt_const
    rintro z ⟨_, q, rfl⟩
    exact le_ciSup hbQ q
  · exact ciSup_le fun q ↦ le_ciSup hbR (q : ℝ)

/-- The all-real threshold distance is measurable because it equals a countable supremum. -/
theorem measurable_kernelCdfDistance (κ : Kernel S ℝ) [IsMarkovKernel κ]
    (ν : Measure ℝ) : Measurable (kernelCdfDistance κ ν) := by
  have heq : kernelCdfDistance κ ν = rationalKernelCdfDistance κ ν :=
    funext (kernelCdfDistance_eq_rational κ ν)
  rw [heq]
  exact measurable_rationalKernelCdfDistance κ ν

/-- Conditional CDF values agree almost everywhere with the conditional
expectation of the corresponding threshold event. -/
theorem conditional_cdf_ae_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (Z : Ω → S) (hY : Measurable Y) (hZ : Measurable Z) (x : ℝ) :
    (fun ω ↦ cdf (condDistrib Y Z μ (Z ω)) x) =ᵐ[μ]
      μ⟦Y ⁻¹' Iic x | MeasurableSpace.comap Z inferInstance⟧ := by
  simp_rw [cdf_eq_real]
  exact condDistrib_ae_eq_condExp hZ hY measurableSet_Iic

/-- The conditional-CDF identities hold simultaneously at all rational thresholds
outside a single null set, which is sufficient for the supremum representation. -/
theorem conditional_cdf_ae_eq_all_rat (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (Z : Ω → S) (hY : Measurable Y) (hZ : Measurable Z) :
    ∀ᵐ ω ∂μ, ∀ q : ℚ, cdf (condDistrib Y Z μ (Z ω)) (q : ℝ) =
      (μ⟦Y ⁻¹' Iic (q : ℝ) | MeasurableSpace.comap Z inferInstance⟧) ω := by
  rw [ae_all_iff]
  exact fun q ↦ conditional_cdf_ae_eq μ Y Z hY hZ (q : ℝ)

/-- The all-real threshold distance from the standard Gaussian law is measurable.
For its conditional-law interpretation, `Y` must also be measurable, as in
`conditional_cdf_ae_eq`; measurability of the total kernel expression itself does not need it. -/
theorem measurable_conditional_gaussian_distance (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (Z : Ω → S) (hZ : Measurable Z) :
    Measurable (fun ω ↦ kernelCdfDistance (condDistrib Y Z μ) (gaussianReal 0 1) (Z ω)) :=
  (measurable_kernelCdfDistance _ _).comp hZ

end ELU
