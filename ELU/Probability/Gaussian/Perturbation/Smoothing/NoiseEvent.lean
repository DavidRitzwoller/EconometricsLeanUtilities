/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Smoothing.CanonicalArray
public import ELU.Probability.Gaussian.Perturbation.Derivatives.ScoreLinear

/-!
# Conditional event probabilities and scores under additive noise
-/

@[expose] public section
open MeasureTheory Real Matrix Set
namespace ELU

variable {D I : Type*} [Fintype I] [DecidableEq I] [Fintype D]
  {E : Set (D → I → ℝ)} {a : ℝ} {H : Matrix I I ℝ}

/-- Noise realizations taking x into E. -/
noncomputable def noiseEvent (a : ℝ) (E : Set (D → I → ℝ)) (x : D → I → ℝ) : Set (D → I → ℝ) :=
  (fun z ↦ x + √a • z) ⁻¹' E

omit [Fintype I] [DecidableEq I] [Fintype D] in
theorem measurableSet_noiseEvent (hm : MeasurableSet E) (a : ℝ) (x : D → I → ℝ) :
    MeasurableSet (noiseEvent a E x) := by
  exact (show Measurable (fun z ↦ x + √a • z) by fun_prop) hm

/-- Conditional probability when the noise covariance is perturbed by H. -/
noncomputable def smoothedEvent (a : ℝ) (E : Set (D → I → ℝ)) (H : Matrix I I ℝ)
    (x : D → I → ℝ) : ℝ := (centeredArrayLaw D (1 + H)).real (noiseEvent a E x)

/-- Directional derivative of the conditional probability at H = 0. -/
noncomputable def smoothScore (a : ℝ) (E : Set (D → I → ℝ)) (H : Matrix I I ℝ)
    (x : D → I → ℝ) : ℝ := arrayScoreMean (noiseEvent a E x) H

theorem smoothedEvent_zero (a : ℝ) (E : Set (D → I → ℝ)) (x : D → I → ℝ) :
    smoothedEvent a E 0 x = (centeredArrayLaw D 1).real (noiseEvent a E x) := by
  rw [smoothedEvent, add_zero]

theorem smoothedEvent_mem (a : ℝ) (E : Set (D → I → ℝ)) (H : Matrix I I ℝ)
    (x : D → I → ℝ) : smoothedEvent a E H x ∈ Icc (0 : ℝ) 1 := by
  have := centeredArrayLaw_probability D (1 + H)
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem measurable_smoothedEvent (hm : MeasurableSet E) (a : ℝ) (H : Matrix I I ℝ) :
    Measurable (smoothedEvent a E H) := by
  have := centeredArrayLaw_probability D (1 + H)
  have he : Measurable (fun z : (D → I → ℝ) × (D → I → ℝ) ↦ z.1 + √a • z.2) := by
    fun_prop
  exact (measurable_measure_prodMk_left (ν := centeredArrayLaw D (1 + H)) (he hm)).ennreal_toReal

theorem measurable_smoothScore (hm : MeasurableSet E) (a : ℝ) (H : Matrix I I ℝ) :
    Measurable (smoothScore a E H) := by
  have := centeredArrayLaw_probability D (1 : Matrix I I ℝ)
  let S := (fun z : (D → I → ℝ) × (D → I → ℝ) ↦ z.1 + √a • z.2) ⁻¹' E
  have he : MeasurableSet S := hm.preimage (by fun_prop)
  have hi := (((measurable_arrayScore (J := D) H).comp
    (measurable_snd (α := D → I → ℝ))).indicator he).stronglyMeasurable
  have hh (x : D → I → ℝ) : smoothScore a E H x =
      ∫ z, S.indicator (arrayScore H ∘ Prod.snd) (x,z) ∂centeredArrayLaw D 1 := by
    rw [smoothScore, arrayScoreMean, ← integral_indicator (measurableSet_noiseEvent hm a x)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z ↦ by
      change (noiseEvent a E x).indicator (arrayScore H) z =
        S.indicator (arrayScore H ∘ Prod.snd) (x,z)
      by_cases hz : x + √a • z ∈ E
      · rw [Set.indicator_of_mem (show z ∈ noiseEvent a E x from hz),
          Set.indicator_of_mem (show (x,z) ∈ S from hz)]
        rfl
      · rw [Set.indicator_of_notMem (show z ∉ noiseEvent a E x from hz),
          Set.indicator_of_notMem (show (x,z) ∉ S from hz)]
  rw [funext hh]
  exact (hi.integral_prod_right' (ν := centeredArrayLaw D 1)).measurable

theorem smoothedEvent_even (hm : MeasurableSet E) (he : ∀ x, -x ∈ E ↔ x ∈ E)
    (hp : (1 + H).PosSemidef) (a : ℝ) (x : D → I → ℝ) :
    smoothedEvent a E H (-x) = smoothedEvent a E H x := by
  have ht : noiseEvent a E (-x) = (fun z ↦ -z) ⁻¹' noiseEvent a E x := by
    ext z
    simp only [noiseEvent, mem_preimage, smul_neg]
    rw [show -x + √a • z = -(x + -(√a • z)) by simp [add_comm], he]
  rw [smoothedEvent, ht]
  exact (centeredArrayLaw_neg D hp).measureReal_preimage
    (measurableSet_noiseEvent hm a x).nullMeasurableSet

end ELU
