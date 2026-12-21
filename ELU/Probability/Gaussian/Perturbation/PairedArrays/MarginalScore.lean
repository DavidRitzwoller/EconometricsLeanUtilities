/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.MarginalVariation
public import ELU.Probability.Gaussian.Perturbation.PairedArrays.CrossEntries

/-!
# Linearity and bounds for the two marginal score terms

The direction itself may be arbitrarily large. The reference covariance
is fixed throughout these identities.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix Real
namespace ELU

variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]
  [DecidableEq I] [DecidableEq J]
  {A H H' : Matrix I I ℝ} {B K K' : Matrix J J ℝ} {R : Matrix I J ℝ}
  {E : Set (D → I → ℝ)} {F : Set (D → J → ℝ)} {c r b : ℝ}

theorem smoothedEvent_unit (hm : MeasurableSet E) (a : ℝ) (A H : Matrix I I ℝ) :
    SecondBound (centeredArrayLaw D A) (smoothedEvent a E H) 1 := by
  have := centeredArrayLaw_probability D A
  refine (secondBound_const zero_le_one).of_le (measurable_smoothedEvent hm a H) fun x ↦ ?_
  have ht := smoothedEvent_mem a E H x
  rw [abs_of_nonneg ht.1]
  exact ht.2

theorem smoothScore_unit (hm : MeasurableSet E) (a : ℝ) (A : Matrix I I ℝ)
    (hh : H.IsHermitian) (hb : 0 ≤ b) (hi : ∀ i j, |H i j| ≤ b) :
    SecondBound (centeredArrayLaw D A) (smoothScore a E H)
      (noiseSize (Fintype.card D) (Fintype.card I) b 1) := by
  have ht := smoothedEvent_unit hm a A 0
  have ht' := secondBound_smoothScore hm hh hb hi (le_refl 1)
    (exp_le_one_iff.mpr (by norm_num)) (by simpa using ht :
      SecondBound (centeredArrayLaw D A) (smoothedEvent a E 0) (√1))
  simpa using ht'

theorem leftMarginalScore_sub (hs : (pairedCov A B R).PosSemidef) (a : ℝ)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hh : H.IsHermitian) (hh' : H'.IsHermitian) :
    leftMarginalScore A B R a E F (H - H') =
      leftMarginalScore A B R a E F H - leftMarginalScore A B R a E F H' := by
  have he : smoothScore a E (H - H') = fun x ↦ smoothScore a E H x - smoothScore a E H' x :=
    funext fun _ ↦ arrayScoreMean_sub _ _ _
  rw [leftMarginalScore, he]
  exact pairedFunctional_sub_left hs
    (smoothScore_unit hm a A hh (crossSize_nonneg _) (crossSize_apply _))
    (smoothScore_unit hm a A hh' (crossSize_nonneg _) (crossSize_apply _))
    (smoothedEvent_unit hn a B 0)

theorem rightMarginalScore_sub (hs : (pairedCov A B R).PosSemidef) (a : ℝ)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hk : K.IsHermitian) (hk' : K'.IsHermitian) :
    rightMarginalScore A B R a E F (K - K') =
      rightMarginalScore A B R a E F K - rightMarginalScore A B R a E F K' := by
  have he : smoothScore a F (K - K') = fun x ↦ smoothScore a F K x - smoothScore a F K' x :=
    funext fun _ ↦ arrayScoreMean_sub _ _ _
  rw [rightMarginalScore, he]
  exact pairedFunctional_sub_right hs (smoothedEvent_unit hm a A 0)
    (smoothScore_unit hn a B hk (crossSize_nonneg _) (crossSize_apply _))
    (smoothScore_unit hn a B hk' (crossSize_nonneg _) (crossSize_apply _))

theorem leftMarginalScore_smul (A : Matrix I I ℝ) (B : Matrix J J ℝ) (R : Matrix I J ℝ)
    (a : ℝ) (E : Set (D → I → ℝ)) (F : Set (D → J → ℝ)) (t : ℝ) (H : Matrix I I ℝ) :
    leftMarginalScore A B R a E F (t • H) = t * leftMarginalScore A B R a E F H := by
  simp only [leftMarginalScore, pairedFunctional, smoothScore, arrayScoreMean_smul,
    covariance_const_mul_left]

theorem rightMarginalScore_smul (A : Matrix I I ℝ) (B : Matrix J J ℝ) (R : Matrix I J ℝ)
    (a : ℝ) (E : Set (D → I → ℝ)) (F : Set (D → J → ℝ)) (t : ℝ) (K : Matrix J J ℝ) :
    rightMarginalScore A B R a E F (t • K) = t * rightMarginalScore A B R a E F K := by
  simp only [rightMarginalScore, pairedFunctional, smoothScore, arrayScoreMean_smul,
    covariance_const_mul_right]

theorem SpectralLower.leftMarginalScore_bound (hs : SpectralLower (pairedCov A B R) c)
    (hc : 0 < c) (hr : 0 ≤ r) (hb : EuclideanBound R r) (a : ℝ)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (hf : ∀ y, -y ∈ F ↔ y ∈ F)
    (hh : H.IsHermitian) (hz : 0 ≤ b) (hi : ∀ i j, |H i j| ≤ b) :
    |leftMarginalScore A B R a E F H| ≤
      (r / c) ^ 2 * noiseSize (Fintype.card D) (Fintype.card I) b 1 := by
  have h0 : ((1 : Matrix J J ℝ) + 0).PosSemidef := by rw [add_zero]; exact .one
  exact (hs.functional_bound hc hr hb (smoothScore_unit hm a A hh hz hi)
    (smoothedEvent_unit hn a B 0) (.inr (smoothedEvent_even hn hf h0 a))).trans_eq (mul_one _)

theorem SpectralLower.rightMarginalScore_bound (hs : SpectralLower (pairedCov A B R) c)
    (hc : 0 < c) (hr : 0 ≤ r) (hb : EuclideanBound R r) (a : ℝ)
    (hm : MeasurableSet E) (hn : MeasurableSet F) (he : ∀ x, -x ∈ E ↔ x ∈ E)
    (hk : K.IsHermitian) (hz : 0 ≤ b) (hj : ∀ i j, |K i j| ≤ b) :
    |rightMarginalScore A B R a E F K| ≤
      (r / c) ^ 2 * noiseSize (Fintype.card D) (Fintype.card J) b 1 := by
  have h0 : ((1 : Matrix I I ℝ) + 0).PosSemidef := by rw [add_zero]; exact .one
  exact (hs.functional_bound hc hr hb (smoothedEvent_unit hm a A 0)
    (smoothScore_unit hn a B hk hz hj) (.inl (smoothedEvent_even hm he h0 a))).trans_eq
      (by rw [mul_one])

end ELU
