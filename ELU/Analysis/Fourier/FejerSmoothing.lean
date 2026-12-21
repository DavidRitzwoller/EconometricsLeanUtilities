/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Analysis.Fourier.FejerLaw
public import ELU.Asymptotics.NormalApproximation.NoiseTail
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Smoothing a distribution by scaled Fejér noise

Integrate the translated kernel distribution against the original
observations. The spatial first moment controls the frequency integrand
down to zero.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Set Filter
namespace ELU

variable (ν μ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
  {T : ℝ}

/-- The CDF of independent additive noise divided by a positive cutoff. -/
theorem scaled_convolution_cdf (ht : 0 < T) (x : ℝ) :
    cdf (ν.map (fun y ↦ y / T) ∗ μ) x = ∫ y, cdf ν (T * (x - y)) ∂μ := by
  have hf : Measurable (fun y ↦ y / T) := measurable_id.div_const _
  have : IsProbabilityMeasure (ν.map (fun y ↦ y / T)) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  rw [Measure.conv_comm, convolution_cdf]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply hf measurableSet_Iic]
  congr 2
  ext z
  simp only [mem_preimage, mem_Iic, div_le_iff₀ ht, mul_comm T]

/-- Absolute integrability in both spatial position and frequency. -/
theorem integrable_fejerWave_prod (hi : Integrable id μ) (T x : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ fejerWave (T * (x - z.1)) z.2)
      (μ.prod (volume.restrict (Ioc 0 1))) := by
  have hm : Measurable (fun z : ℝ × ℝ ↦ fejerWave (T * (x - z.1)) z.2) := by
    unfold fejerWave
    fun_prop
  have hh : Integrable (fun y ↦ |T * (x - y)|) μ :=
    (((integrable_const x).sub hi).const_mul T).abs
  refine (hh.comp_fst _).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem measurableSet_Ioc)] with z hz
  rw [Real.norm_eq_abs]
  exact fejerWave_le _ hz

/-- The triangular-frequency integral for a smoothed CDF. Only the
constant term remains when evaluating the kernel at its center. -/
theorem fejer_smoothing_cdf (hi : Integrable id μ) (ht : 0 < T) (x : ℝ) :
    cdf (fejerLaw.map (fun y ↦ y / T) ∗ μ) x = cdf fejerLaw 0 +
      (∫ u in Ioc (0 : ℝ) 1, ∫ y, fejerWave (T * (x - y)) u ∂μ) / fejerMass := by
  have := fejerLaw_probability
  have hh := integrable_fejerWave_prod μ hi T x
  have hh' : Integrable (fun y ↦ fejerPrimitive (T * (x - y))) μ := hh.integral_prod_left
  rw [scaled_convolution_cdf fejerLaw μ ht]
  simp_rw [fun y : ℝ ↦ fejerLaw_cdf_add (T * (x - y))]
  rw [integral_add (integrable_const _) (hh'.div_const _), integral_const,
    probReal_univ, one_smul, integral_div]
  unfold fejerPrimitive
  rw [integral_integral_swap hh]

end ELU
