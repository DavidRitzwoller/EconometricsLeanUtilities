/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Likelihood.VarianceScore
public import ELU.Analysis.Differentiation.ScoreRule
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Likelihood derivatives for an arbitrary fixed event

The derivative of the event probability integrates the score over
the event. The second derivative integrates the square of the score
plus its derivative at fixed observations.
-/

@[expose] public section
open MeasureTheory Real Filter
open scoped Topology
namespace ELU

variable {u v x p q : ℝ} {U V : ℝ → ℝ} {d : ℕ} {W : PairSample d → ℝ}
  {A : Set (PairSample d)}

/-- Probability of a fixed event under independent normal pairs. -/
noncomputable def varianceProb (A : Set (PairSample d)) (u v : ℝ) : ℝ :=
  (varianceSample d u v).real A

/-- First derivative in the raw variance coordinates. -/
noncomputable def scoreMean (A : Set (PairSample d)) (u v p q : ℝ) : ℝ :=
  ∫ z in A, varianceScore u v p q z ∂varianceSample d u v

/-- Derivative of the directional score in its own direction. -/
noncomputable def varianceCurvature (u v p q : ℝ) (z : PairSample d) : ℝ :=
  -(p / u)^2 * (leftChi u z + d / 2) + -(q / v)^2 * (rightChi v z + d / 2)

/-- Second derivative in the raw variance coordinates. -/
noncomputable def scoreSecond (A : Set (PairSample d)) (u v p q : ℝ) : ℝ :=
  ∫ z in A, varianceScore u v p q z ^ 2 + varianceCurvature u v p q z ∂varianceSample d u v

theorem varianceSample_scoreRule (hu : 0 < U x) (hv : 0 < V x)
    (hU : ∀ t, HasDerivAt U p t) (hV : ∀ t, HasDerivAt V q t)
    (hA : MeasurableSet A) (hW : ∀ u v, 0 < u → 0 < v → AllMoments (varianceSample d u v) W) :
    ScoreRule (fun t ↦ (varianceSample d (U t) (V t)).restrict A)
      (varianceScore (U x) (V x) p q) x (fun _ ↦ W) (fun _ ↦ 0) := by
  unfold ScoreRule
  simp only [add_zero]
  refine ⟨?_, ((varianceScore_allMoments d hu hv p q).mul
    (hW _ _ hu hv)).integrable.integrableOn, ?_⟩
  · filter_upwards [(hU x).continuousAt.eventually (lt_mem_nhds hu),
      (hV x).continuousAt.eventually (lt_mem_nhds hv)] with t ht ht'
    exact (hW _ _ ht ht').integrable.integrableOn
  have hi : AllMoments (varianceSample d (U x) (V x)) (A.indicator W) :=
    fun r hr ↦ ((hW _ _ hu hv) r hr).indicator hA.nullMeasurableSet
  have hh := hasDerivAt_varianceSample_integral hu hv hU hV hi
  simp_rw [← Set.indicator_mul_right, integral_indicator hA] at hh
  exact hh

theorem hasDerivAt_varianceProb (hu : 0 < U x) (hv : 0 < V x)
    (hU : ∀ t, HasDerivAt U p t) (hV : ∀ t, HasDerivAt V q t) (hA : MeasurableSet A) :
    HasDerivAt (fun t ↦ varianceProb A (U t) (V t))
      (scoreMean A (U x) (V x) p q) x := by
  have hh := (varianceSample_scoreRule hu hv hU hV hA (fun _ _ _ _ ↦ allMoments_const 1)).2.2
  simpa only [setIntegral_const, smul_eq_mul, mul_one, add_zero, varianceProb, scoreMean] using hh

theorem scoreRule_component {Ω : Type*} [MeasurableSpace Ω] {μ : ℝ → Measure Ω}
    {S X : Ω → ℝ} {b : ℝ} (hu : 0 < U x) (hU : HasDerivAt U p x)
    (hX : ScoreRule μ S x (fun _ ↦ X) (fun _ ↦ 0))
    (hc : ScoreRule μ S x (fun _ _ ↦ -b) (fun _ ↦ 0)) :
    ScoreRule μ S x (fun t z ↦ p / (2 * U t) * (X z / U t - b))
      (fun z ↦ -(p / U x)^2 * (X z / U x - b + b / 2)) := by
  have hi := (hasDerivAt_const x (1 : ℝ)).div hU hu.ne'
  have ha := (hasDerivAt_const x p).div (hU.const_mul 2) (by dsimp; positivity)
  refine (((hX.mul hi).add hc).mul ha).congr (fun t z ↦ ?_) (fun z ↦ ?_)
  · simp only [Pi.div_apply]
    rw [one_div, inv_mul_eq_div, sub_eq_add_neg]
  · simp only [Pi.div_apply]
    field_simp
    ring

theorem hasDerivAt_scoreMean (hu : 0 < U x) (hv : 0 < V x)
    (hU : ∀ t, HasDerivAt U p t) (hV : ∀ t, HasDerivAt V q t) (hA : MeasurableSet A) :
    HasDerivAt (fun t ↦ scoreMean A (U t) (V t) p q)
      (scoreSecond A (U x) (V x) p q) x := by
  have hc := varianceSample_scoreRule hu hv hU hV hA (fun _ _ _ _ ↦ allMoments_const (-(d : ℝ)))
  have h1 := varianceSample_scoreRule hu hv hU hV hA (fun _ _ ↦ allMoments_leftSquares d)
  have h2 := varianceSample_scoreRule hu hv hU hV hA (fun _ _ ↦ allMoments_rightSquares d)
  have hh := ((scoreRule_component hu (hU x) h1 hc).add
    (scoreRule_component hv (hV x) h2 hc)).2.2
  unfold scoreSecond
  simp only [sq]
  exact hh

end ELU
