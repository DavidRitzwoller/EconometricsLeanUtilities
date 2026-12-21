/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.PairedArrays.MarginalScore
public import ELU.Probability.Gaussian.Perturbation.Derivatives.ScoreReflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd score terms under a symmetry of the paired Gaussian law
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix
namespace ELU

variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]
  [DecidableEq I] [DecidableEq J]
  {A H : Matrix I I ℝ} {B K : Matrix J J ℝ} {R : Matrix I J ℝ}
  {E : Set (D → I → ℝ)} {F : Set (D → J → ℝ)} {s : I → ℝ} {t : J → ℝ}

theorem paired_sign_preserving (D : Type*) [Fintype D] (h : (pairedCov A B R).PosSemidef)
    (ha : ∀ i j, s i * A i j * s j = A i j) (hb : ∀ i j, t i * B i j * t j = B i j)
    (hr : ∀ i j, s i * R i j * t j = R i j) :
    MeasurePreserving (signRows (Sum.elim s t)) (centeredArrayLaw D (pairedCov A B R))
      (centeredArrayLaw D (pairedCov A B R)) := by
  apply signRows_preserving D h
  rintro (i|i) (j|j)
  · exact ha i j
  · exact hr i j
  · change t i * R j i * s j = R j i
    exact (show t i * R j i * s j = s j * R j i * t i by ring).trans (hr j i)
  · exact hb i j

theorem pairedFunctional_sign (h : (pairedCov A B R).PosSemidef)
    (ha : ∀ i j, s i * A i j * s j = A i j) (hb : ∀ i j, t i * B i j * t j = B i j)
    (hr : ∀ i j, s i * R i j * t j = R i j)
    {f : (D → I → ℝ) → ℝ} {g : (D → J → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g) :
    pairedFunctional A B R f g =
      pairedFunctional A B R (fun x ↦ f (signRows s x)) (fun y ↦ g (signRows t y)) := by
  have hu := paired_sign_preserving D h ha hb hr
  have hm : Measurable (fun x : D → I ⊕ J → ℝ ↦ f (leftArray x)) := hf.comp measurable_leftArray
  have hn : Measurable (fun x : D → I ⊕ J → ℝ ↦ g (rightArray x)) := hg.comp measurable_rightArray
  unfold pairedFunctional
  conv_lhs => rw [← hu.map_eq]
  rw [covariance_map_fun hm.aestronglyMeasurable hn.aestronglyMeasurable hu.aemeasurable]
  rfl

omit [Fintype I] [Fintype D] [DecidableEq I] in
theorem signRows_one (x : D → I → ℝ) : signRows 1 x = x := by
  funext d i
  simp [signRows]

theorem leftMarginalScore_zero (h : (pairedCov A B R).PosSemidef)
    (ha : ∀ i j, s i * A i j * s j = A i j) (hr : ∀ i j, s i * R i j = R i j)
    (hs : ∀ i, s i ^ 2 = 1) (hh : ∀ i j, s i * H i j * s j = -H i j)
    (a : ℝ) (hm : MeasurableSet E) (hn : MeasurableSet F) (he : RowSignInvariant E) :
    leftMarginalScore A B R a E F H = 0 := by
  have ht := pairedFunctional_sign (t := 1) h ha (by simp)
    (fun i j ↦ by simp [hr]) (measurable_smoothScore hm a H) (measurable_smoothedEvent hn a 0)
  simp only [he.smoothScore_neg hm hs hh, signRows_one, pairedFunctional,
    covariance_fun_neg_left] at ht
  unfold leftMarginalScore pairedFunctional
  linarith only [ht]

theorem rightMarginalScore_zero (h : (pairedCov A B R).PosSemidef)
    (hb : ∀ i j, t i * B i j * t j = B i j) (hr : ∀ i j, R i j * t j = R i j)
    (ht : ∀ i, t i ^ 2 = 1) (hk : ∀ i j, t i * K i j * t j = -K i j)
    (a : ℝ) (hm : MeasurableSet E) (hn : MeasurableSet F) (hf : RowSignInvariant F) :
    rightMarginalScore A B R a E F K = 0 := by
  have hu := pairedFunctional_sign (s := 1) h (by simp) hb
    (fun i j ↦ by simp [hr]) (measurable_smoothedEvent hm a 0) (measurable_smoothScore hn a K)
  simp only [hf.smoothScore_neg hn ht hk, signRows_one, pairedFunctional,
    covariance_fun_neg_right] at hu
  unfold rightMarginalScore pairedFunctional
  linarith only [hu]

end ELU
