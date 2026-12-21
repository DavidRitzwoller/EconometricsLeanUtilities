/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.GaussianTaylor
public import ELU.Probability.ConditionalRareEvents
public import ELU.Probability.ArrayFilter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed symmetric intervals under a Gaussian approximation

The lower endpoint uses a strict tail. This permits atoms in the
approximating distribution, even for an interval of radius zero.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ProbabilityTheory Topology
namespace ELU

/-- Reflection identity for the standard Gaussian distribution function. -/
theorem stdGaussian_cdf_neg (x : ℝ) :
    cdf (gaussianReal 0 1) (-x) = 1 - cdf (gaussianReal 0 1) x := by
  let G := gaussianReal 0 1
  let _ : NullSingletonClass G := nullSingletonClass_gaussianReal one_ne_zero
  have h : G.map (fun y ↦ -y) = G := by simp [G,gaussianReal_map_neg]
  have he : (fun y : ℝ ↦ -y) ⁻¹' Iic (-x) = (Iio x)ᶜ := by ext; simp
  simp only [cdf_eq_real]
  change G.real (Iic (-x)) = 1 - G.real (Iic x)
  conv_lhs => rw [← h,measureReal_def,Measure.map_apply measurable_neg measurableSet_Iic,he]
  change G.real (Iio x)ᶜ = _
  rw [measureReal_compl measurableSet_Iio,probReal_univ,measureReal_congr Iio_ae_eq_Iic]

/-- A positive two-sided critical value exists for every interior level. -/
theorem exists_stdGaussian_critical {α : ℝ} (ha : 0 < α) (hb : α < 1) :
    ∃ z : ℝ, 0 < z ∧ cdf (gaussianReal 0 1) z = 1 - α / 2 := by
  let G := gaussianReal 0 1
  have h0 := stdGaussian_cdf_neg 0
  rw [neg_zero] at h0
  have hlow : cdf G 0 < 1 - α / 2 := by unfold G; linarith
  obtain ⟨b,hb',ht⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((tendsto_cdf_atTop G).eventually (lt_mem_nhds (show 1 - α / 2 < 1 by linarith)))).exists
  have hc : Continuous (cdf G) := continuous_iff_continuousAt.mpr fun x ↦
    (gaussian_cdf_deriv x).continuousAt
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hb' hc.continuousOn
    (show 1 - α / 2 ∈ Icc (cdf G 0) (cdf G b) from ⟨hlow.le,ht.le⟩)
  exact ⟨z,lt_of_le_of_ne hz.1 (fun h ↦ hlow.ne (by rw [h,he])),he⟩

/-- Twice the Kolmogorov distance controls the closed symmetric interval error. -/
theorem kernel_symmetric_error {L : Type*} [MeasurableSpace L] (κ : Kernel L ℝ)
    [IsMarkovKernel κ] (s : L) {t : ℝ} (ht : 0 ≤ t) :
    |(κ s).real {x | |x| ≤ t} - (2 * cdf (gaussianReal 0 1) t - 1)| ≤
      2 * kernelCdfDistance κ (gaussianReal 0 1) s := by
  let G := gaussianReal 0 1
  let d := kernelCdfDistance κ G s
  have bound (x : ℝ) : |cdf (κ s) x - cdf G x| ≤ d :=
    le_ciSup (f := fun y ↦ |cdf (κ s) y - cdf G y|)
      ⟨1, by rintro _ ⟨y,rfl⟩; exact abs_cdf_sub_cdf_le_one _ _ _⟩ x
  have hlo : cdf G (-t) - d ≤ (κ s).real (Iio (-t)) := by
    have hc : ContinuousAt (cdf G) (-t) := (gaussian_cdf_deriv _).continuousAt
    apply le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Iio (-t)) (hc.tendsto.sub_const d))
    filter_upwards [self_mem_nhdsWithin] with x hx
    refine le_trans (b := cdf (κ s) x) (by linarith [(abs_le.mp (bound x)).1]) ?_
    rw [cdf_eq_real]
    exact measureReal_mono (Iic_subset_Iio.mpr hx)
  have hhi : (κ s).real (Iio (-t)) ≤ cdf G (-t) + d := by
    refine (measureReal_mono Iio_subset_Iic_self).trans ?_
    rw [← cdf_eq_real]
    linarith [(abs_le.mp (bound (-t))).2]
  have hsub : Iio (-t) ⊆ Iic t := fun x hx ↦
    (show x < -t from hx).le.trans (by linarith)
  rw [show {x : ℝ | |x| ≤ t} = Iic t \ Iio (-t) by ext; simp [abs_le,and_comm],
    measureReal_sdiff hsub measurableSet_Iio,← cdf_eq_real]
  have hn : cdf G (-t) = 1 - cdf G t := stdGaussian_cdf_neg t
  change |cdf (κ s) t - _ - (2 * cdf G t - 1)| ≤ 2 * d
  rw [abs_le]
  constructor <;> linarith only [hlo,hhi,hn,(abs_le.mp (bound t)).1,(abs_le.mp (bound t)).2]

end ELU
