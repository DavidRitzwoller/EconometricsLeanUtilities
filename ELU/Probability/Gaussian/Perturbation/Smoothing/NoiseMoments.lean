/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Smoothing.ArrayNoise
public import ELU.Probability.Gaussian.Perturbation.Smoothing.NoiseEvent
public import ELU.Probability.Gaussian.Perturbation.Smoothing.SecondBound

/-!
# Gaussian convolution of a fixed event
-/

@[expose] public section
open MeasureTheory Real Matrix
namespace ELU

theorem product_event_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν] {S : Set (α × β)}
    (hs : MeasurableSet S) :
    (μ.prod ν).real S = ∫ x, ν.real (Prod.mk x ⁻¹' S) ∂μ := by
  simp only [measureReal_def]
  rw [Measure.prod_apply hs, integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
    (Filter.Eventually.of_forall fun x ↦ measure_lt_top ν _)]

variable {D I : Type*} [Fintype I] [DecidableEq I] [Fintype D]
  {E : Set (D → I → ℝ)} {a p : ℝ} {A H : Matrix I I ℝ}

theorem mean_smoothedEvent (hm : MeasurableSet E) (ha : A.PosSemidef)
    (hh : (1 + H).PosSemidef) (hs : 0 ≤ a) :
    (∫ x, smoothedEvent a E H x ∂centeredArrayLaw D A) =
      (centeredArrayLaw D (A + a • (1 + H))).real E := by
  classical
  have := centeredArrayLaw_probability D (1 + H)
  have hg := gaussianArray_add_noise D ha hh hs
  have he : Measurable (fun z : (D → I → ℝ) × (D → I → ℝ) ↦ z.1 + √a • z.2) := by
    fun_prop
  rw [← hg.law (ha.add (hh.smul hs)), measureReal_def, Measure.map_apply he hm,
    ← measureReal_def, product_event_integral (he hm)]
  rfl

theorem secondBound_smoothedEvent (hm : MeasurableSet E) (ha : A.PosSemidef)
    (hh : (1 + H).PosSemidef) (hs : 0 ≤ a)
    (hp : (centeredArrayLaw D (A + a • (1 + H))).real E ≤ p) :
    SecondBound (centeredArrayLaw D A) (smoothedEvent a E H) (√p) := by
  have := centeredArrayLaw_probability D A
  exact secondBound_probability (measurable_smoothedEvent hm a H) (smoothedEvent_mem a E H)
    ((mean_smoothedEvent hm ha hh hs).trans_le hp)

end ELU
