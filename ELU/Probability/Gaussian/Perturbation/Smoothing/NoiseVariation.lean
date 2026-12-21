/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Smoothing.NoiseMoments
public import ELU.Probability.Gaussian.Perturbation.Derivatives.ArrayEndpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second moment bounds for a change in the noise covariance

Only the two endpoint probabilities are required. There is no condition
on the product of dimension, logarithmic level and perturbation size.
-/

@[expose] public section
open MeasureTheory Real Matrix
namespace ELU

/-- Size of the relative probability variation for d columns, n rows
and an entrywise perturbation of size r. -/
noncomputable def noiseSize (d n : ℕ) (r L : ℝ) : ℝ :=
  4 * (4 * (n * r)) * quadraticLevel (d * n) L

/-- A first order approximation in the norm of square integrable functions. -/
structure NoiseVariation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g h : Ω → ℝ) (u p : ℝ) : Prop where
  initial : SecondBound μ f (√p)
  final : SecondBound μ g (√p)
  score : SecondBound μ h (u * √p)
  change : SecondBound μ (fun x ↦ g x - f x) (4 * exp 1 * u * √p)
  remainder : SecondBound μ (fun x ↦ g x - f x - h x) (12 * exp 1 * u ^ 2 * √p)

variable {D I : Type*} [Fintype I] [DecidableEq I] [Fintype D]
  {E : Set (D → I → ℝ)} {a p r L : ℝ} {A H : Matrix I I ℝ}

theorem noiseSize_nonneg (d n : ℕ) (hr : 0 ≤ r) (hl : 1 ≤ L) : 0 ≤ noiseSize d n r L := by
  have hL : 0 < L := by linarith
  unfold noiseSize quadraticLevel
  positivity

theorem secondBound_floor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hl : 1 ≤ L) (hp : exp (-L) ≤ p) :
    SecondBound μ (fun _ ↦ exp (-L)) (√p) := by
  refine (secondBound_const (exp_pos (-L)).le).mono (le_sqrt_of_sq_le ?_)
  rw [sq]
  exact (mul_le_of_le_one_right (exp_pos _).le (exp_le_one_iff.mpr (by linarith))).trans hp

theorem secondBound_smoothScore (hm : MeasurableSet E)
    (hh : H.IsHermitian) (hr : 0 ≤ r) (he : ∀ i k, |H i k| ≤ r)
    (hl : 1 ≤ L) (hp : exp (-L) ≤ p)
    (h0 : SecondBound (centeredArrayLaw D A) (smoothedEvent a E 0) (√p)) :
    SecondBound (centeredArrayLaw D A) (smoothScore a E H)
      (noiseSize (Fintype.card D) (Fintype.card I) r L * √p) := by
  have := centeredArrayLaw_probability D A
  let v := (Fintype.card I : ℝ) * r
  let q := quadraticLevel (Fintype.card (D × I)) L
  have hv : 0 ≤ v := by unfold v; positivity
  have hq : 0 < q := quadraticLevel_pos _ (by linarith)
  have ht := (h0.add (secondBound_floor hl hp)).scale (by positivity : 0 ≤ 4 * v * q)
  refine (ht.of_le (measurable_smoothScore hm a H) ?_).mono ?_
  · intro x
    rw [smoothedEvent_zero]
    exact arrayScoreMean_bound (measurableSet_noiseEvent hm a x) hh hv
      (eigenvalue_abs_of_entry hh hr he) hl
  · unfold noiseSize
    rw [← Fintype.card_prod]
    change 4 * v * q * (√p + √p) ≤ 4 * (4 * v) * q * √p
    linarith only [mul_nonneg (mul_nonneg hv hq.le) (sqrt_nonneg p)]

theorem noiseVariation_of_endpoints (hm : MeasurableSet E)
    (hh : H.IsHermitian) (hr : 0 ≤ r) (he : ∀ i k, |H i k| ≤ r)
    (hs : Fintype.card I * r ≤ 3 / 4) (hl : 1 ≤ L) (hp : exp (-L) ≤ p)
    (h0 : SecondBound (centeredArrayLaw D A) (smoothedEvent a E 0) (√p))
    (h1 : SecondBound (centeredArrayLaw D A) (smoothedEvent a E H) (√p)) :
    NoiseVariation (centeredArrayLaw D A) (smoothedEvent a E 0) (smoothedEvent a E H)
      (smoothScore a E H) (noiseSize (Fintype.card D) (Fintype.card I) r L) p := by
  have := centeredArrayLaw_probability D A
  let u := noiseSize (Fintype.card D) (Fintype.card I) r L
  have hu : 0 ≤ u := noiseSize_nonneg _ _ hr hl
  let b (x : D → I → ℝ) := smoothedEvent a E 0 x + smoothedEvent a E H x + 2 * exp (-L)
  have hb : SecondBound (centeredArrayLaw D A) b (4 * √p) :=
    ((h0.add h1).add ((secondBound_floor hl hp).scale (by norm_num : (0 : ℝ) ≤ 2))).mono
      (by linarith)
  have ht (x : D → I → ℝ) :
      |smoothedEvent a E H x - smoothedEvent a E 0 x| ≤ exp 1 * u * b x ∧
      |smoothedEvent a E H x - smoothedEvent a E 0 x - smoothScore a E H x| ≤
        3 * exp 1 * u ^ 2 * b x := by
    unfold b u noiseSize
    rw [smoothedEvent_zero]
    simpa only [Fintype.card_prod, smoothedEvent, smoothScore] using
      arrayProb_endpoints (measurableSet_noiseEvent hm a x) hh (by positivity)
        hs (eigenvalue_abs_of_entry hh hr he) hl
  have hf := h1.measurable.sub h0.measurable
  refine ⟨h0, h1, secondBound_smoothScore hm hh hr he hl hp h0, ?_, ?_⟩
  · exact ((hb.scale (by positivity : 0 ≤ exp 1 * u)).of_le hf fun x ↦ (ht x).1).mono
      (le_of_eq (by unfold u; ring))
  · exact ((hb.scale (by positivity : 0 ≤ 3 * exp 1 * u ^ 2)).of_le
      (hf.sub (measurable_smoothScore hm a H)) fun x ↦ (ht x).2).mono
      (le_of_eq (by unfold u; ring))

theorem noiseVariation (hm : MeasurableSet E) (ha : A.PosSemidef) (hs : 0 ≤ a)
    (hh : H.IsHermitian) (hr : 0 ≤ r) (he : ∀ i k, |H i k| ≤ r)
    (hsz : Fintype.card I * r ≤ 3 / 4) (hl : 1 ≤ L) (hp : exp (-L) ≤ p)
    (h0 : (centeredArrayLaw D (A + a • (1 : Matrix I I ℝ))).real E ≤ p)
    (h1 : (centeredArrayLaw D (A + a • (1 + H))).real E ≤ p) :
    NoiseVariation (centeredArrayLaw D A) (smoothedEvent a E 0) (smoothedEvent a E H)
      (smoothScore a E H) (noiseSize (Fintype.card D) (Fintype.card I) r L) p := by
  have hn := ((spectralLower_identity_add hh hr he).posDef (by linarith)).posSemidef
  exact noiseVariation_of_endpoints hm hh hr he hsz hl hp
    (secondBound_smoothedEvent hm ha (by rw [add_zero]; exact .one) hs (by simpa using h0))
    (secondBound_smoothedEvent hm ha hn hs h1)

end ELU
