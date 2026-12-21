/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Perturbation.Derivatives.DiagonalDerivative
public import ELU.Probability.Gaussian.Likelihood.VarianceEvent
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Derivatives of fixed-event probabilities for diagonal normal laws

The event need only be measurable. In particular it can be the preimage
of a threshold event under a fixed orthogonal change of coordinates.
-/

@[expose] public section
open MeasureTheory Filter Finset
open scoped Topology
namespace ELU

theorem ScoreRule.sum {Ω I : Type*} [MeasurableSpace Ω] {μ : ℝ → Measure Ω}
    {S : Ω → ℝ} {F : I → ℝ → Ω → ℝ} {D : I → Ω → ℝ} {x : ℝ} (s : Finset I)
    (h : ∀ i, ScoreRule μ S x (F i) (D i)) :
    ScoreRule μ S x (fun t z ↦ ∑ i ∈ s, F i t z) (fun z ↦ ∑ i ∈ s, D i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, ScoreRule, mul_zero, add_zero, integral_zero]
    exact ⟨.of_forall (fun _ ↦ integrable_zero _ _ _), integrable_zero _ _ _,
      hasDerivAt_const _ _⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

variable {I : Type*} [Fintype I] {U : ℝ → I → ℝ} {p : I → ℝ} {t : ℝ}
  {W : (I → ℝ) → ℝ} {A : Set (I → ℝ)}

/-- Probability of an event under independent centered Gaussian coordinates. -/
noncomputable def diagonalProb (A : Set (I → ℝ)) (u : I → ℝ) : ℝ :=
  (diagonalNormal u).real A

/-- Integral of the likelihood score over an event. -/
noncomputable def diagonalMean (A : Set (I → ℝ)) (u p : I → ℝ) : ℝ :=
  ∫ x in A, diagonalScore u p x ∂diagonalNormal u

/-- Integral of the second derivative of the density relative to its value. -/
noncomputable def diagonalSecond (A : Set (I → ℝ)) (u p : I → ℝ) : ℝ :=
  ∫ x in A, diagonalScore u p x ^ 2 + diagonalCurvature u p x ∂diagonalNormal u

theorem diagonalNormal_scoreRule (hu : ∀ i, 0 < U t i)
    (hp : ∀ y i, HasDerivAt (fun a ↦ U a i) (p i) y) (hA : MeasurableSet A)
    (hw : ∀ u, AllMoments (diagonalNormal u) W) :
    ScoreRule (fun y ↦ (diagonalNormal (U y)).restrict A)
      (diagonalScore (U t) p) t (fun _ ↦ W) (fun _ ↦ 0) := by
  unfold ScoreRule
  simp only [add_zero]
  refine ⟨.of_forall fun y ↦ (hw (U y)).integrable.integrableOn,
    ((diagonalScore_moments (U t) p).mul (hw _)).integrable.integrableOn, ?_⟩
  have hi : AllMoments (diagonalNormal (U t)) (A.indicator W) :=
    fun r hr ↦ ((hw _) r hr).indicator hA.nullMeasurableSet
  have hh := hasDerivAt_diagonalNormal_integral hu hp hi
  simp_rw [← Set.indicator_mul_right, integral_indicator hA] at hh
  exact hh

theorem hasDerivAt_diagonalProb (hu : ∀ i, 0 < U t i)
    (hp : ∀ y i, HasDerivAt (fun a ↦ U a i) (p i) y) (hA : MeasurableSet A) :
    HasDerivAt (fun y ↦ diagonalProb A (U y)) (diagonalMean A (U t) p) t := by
  have hh := (diagonalNormal_scoreRule hu hp hA (fun _ ↦ allMoments_const 1)).2.2
  simpa only [setIntegral_const, smul_eq_mul, mul_one, add_zero, diagonalProb, diagonalMean]
    using hh

theorem hasDerivAt_diagonalMean (hu : ∀ i, 0 < U t i)
    (hp : ∀ y i, HasDerivAt (fun a ↦ U a i) (p i) y) (hA : MeasurableSet A) :
    HasDerivAt (fun y ↦ diagonalMean A (U y) p) (diagonalSecond A (U t) p) t := by
  have hc := diagonalNormal_scoreRule hu hp hA (fun _ ↦ allMoments_const (-1))
  have hh (i : I) := scoreRule_component (b := 1) (hu i) (hp t i)
    (diagonalNormal_scoreRule hu hp hA (fun u ↦ (diagonal_coordinate_moments u i).pow 2)) hc
  have hd := (ScoreRule.sum univ hh).2.2
  unfold diagonalSecond
  simp only [sq]
  exact hd

end ELU
