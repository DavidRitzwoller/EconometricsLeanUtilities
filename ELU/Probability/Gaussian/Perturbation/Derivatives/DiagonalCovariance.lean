/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalBounds
public import ELU.Probability.Conditional.EventCovariance
public import ELU.Analysis.Differentiation.SegmentChange
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A Taylor bound for the covariance of fixed Gaussian events

The first event alone can supply the probability envelope. The bound
also covers a product of arbitrary independent Gaussian blocks by
taking the index set to be a product.
-/

@[expose] public section
open MeasureTheory Set Real
namespace ELU

variable {I : Type*} [Fintype I] {u p : I → ℝ} {U : ℝ → I → ℝ}
  {A B : Set (I → ℝ)} {M L q t : ℝ}

/-- First derivative of the covariance of two indicators. -/
noncomputable def diagonalCovMean (A B : Set (I → ℝ)) (u p : I → ℝ) : ℝ :=
  diagonalMean (A ∩ B) u p -
    (diagonalMean A u p * diagonalProb B u + diagonalProb A u * diagonalMean B u p)

/-- Second derivative of the covariance of two indicators. -/
noncomputable def diagonalCovSecond (A B : Set (I → ℝ)) (u p : I → ℝ) : ℝ :=
  diagonalSecond (A ∩ B) u p -
    (diagonalSecond A u p * diagonalProb B u + diagonalMean A u p * diagonalMean B u p +
      (diagonalMean A u p * diagonalMean B u p + diagonalProb A u * diagonalSecond B u p))

theorem hasDerivAt_diagonalCov (hu : ∀ i, 0 < U t i)
    (hp : ∀ y i, HasDerivAt (fun a ↦ U a i) (p i) y) (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    HasDerivAt (fun y ↦ eventCov (diagonalNormal (U y)) A B)
      (diagonalCovMean A B (U t) p) t :=
  (hasDerivAt_diagonalProb hu hp (hA.inter hB)).sub
    ((hasDerivAt_diagonalProb hu hp hA).mul (hasDerivAt_diagonalProb hu hp hB))

theorem hasDerivAt_diagonalCovMean (hu : ∀ i, 0 < U t i)
    (hp : ∀ y i, HasDerivAt (fun a ↦ U a i) (p i) y) (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    HasDerivAt (fun y ↦ diagonalCovMean A B (U y) p)
      (diagonalCovSecond A B (U t) p) t :=
  (hasDerivAt_diagonalMean hu hp (hA.inter hB)).sub
    (((hasDerivAt_diagonalMean hu hp hA).mul (hasDerivAt_diagonalProb hu hp hB)).add
      ((hasDerivAt_diagonalProb hu hp hA).mul (hasDerivAt_diagonalMean hu hp hB)))

theorem diagonal_event_bounds (hu : ∀ i, 0 < u i) (hm : 0 ≤ M)
    (hp : ∀ i, |p i / u i| ≤ M) (hL : 1 ≤ L) (he : exp (-L) ≤ q)
    (hq : diagonalProb A u ≤ q) :
    |diagonalMean A u p| ≤ 8 * M * quadraticLevel (Fintype.card I) L * q ∧
    |diagonalSecond A u p| ≤ 82 * M ^ 2 * quadraticLevel (Fintype.card I) L ^ 2 * q := by
  have hl := quadraticLevel_pos (Fintype.card I) (show 0 < L by linarith)
  constructor
  · refine (diagonalMean_bound A hu hm hp hL).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add hq he) (by positivity :
      0 ≤ 4 * M * quadraticLevel (Fintype.card I) L)).trans (le_of_eq (by ring))
  · refine (diagonalSecond_bound A hu hm hp hL).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add hq he) (by positivity :
      0 ≤ 41 * M ^ 2 * quadraticLevel (Fintype.card I) L ^ 2)).trans (le_of_eq (by ring))

theorem diagonalCovSecond_bound (B : Set (I → ℝ)) (hu : ∀ i, 0 < u i) (hm : 0 ≤ M)
    (hp : ∀ i, |p i / u i| ≤ M) (hL : 1 ≤ L) (he : exp (-L) ≤ q)
    (hq : diagonalProb A u ≤ q) :
    |diagonalCovSecond A B u p| ≤ 374 * M ^ 2 * quadraticLevel (Fintype.card I) L ^ 2 * q := by
  have hi : diagonalProb (A ∩ B) u ≤ q := (measureReal_mono inter_subset_left).trans hq
  have ha := diagonal_event_bounds hu hm hp hL he hq
  have hb := diagonal_event_bounds (A := B) hu hm hp hL
    (exp_le_one_iff.mpr (by linarith : -L ≤ 0)) measureReal_le_one
  have hj := (diagonal_event_bounds hu hm hp hL he hi).2
  have hc := mul_le_mul ha.1 hb.1 (abs_nonneg _) ((abs_nonneg _).trans ha.1)
  have h1 := mul_le_mul ha.2 (show |diagonalProb B u| ≤ 1 by
    rw [abs_of_nonneg (show 0 ≤ diagonalProb B u from measureReal_nonneg)]
    exact measureReal_le_one) (abs_nonneg _) ((abs_nonneg _).trans ha.2)
  have h2 := mul_le_mul (show |diagonalProb A u| ≤ q by
    rwa [abs_of_nonneg (show 0 ≤ diagonalProb A u from measureReal_nonneg)])
    hb.2 (abs_nonneg _) ((exp_pos _).le.trans he)
  rw [← abs_mul] at hc h1 h2
  unfold diagonalCovSecond
  refine (abs_sub _ _).trans ((add_le_add hj ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h1 hc))
      ((abs_add_le _ _).trans (add_le_add hc h2))))).trans ?_)
  exact le_of_eq (by ring)

theorem diagonalCov_remainder (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, 0 < U t i)
    (hp : ∀ y i, HasDerivAt (fun a ↦ U a i) (p i) y) (hm : 0 ≤ M)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, |p i / U t i| ≤ M)
    (hL : 1 ≤ L) (he : exp (-L) ≤ q)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, diagonalProb A (U t) ≤ q) :
    |eventCov (diagonalNormal (U 1)) A B - eventCov (diagonalNormal (U 0)) A B -
      diagonalCovMean A B (U 0) p| ≤
        374 * M ^ 2 * quadraticLevel (Fintype.card I) L ^ 2 * q :=
  segment_remainder (fun t ht ↦ hasDerivAt_diagonalCov (hu t ht) hp hA hB)
    (fun t ht ↦ hasDerivAt_diagonalCovMean (hu t ht) hp hA hB)
    (fun t ht ↦ diagonalCovSecond_bound B (hu t ht) hm (hs t ht) hL he (hq t ht))

end ELU
