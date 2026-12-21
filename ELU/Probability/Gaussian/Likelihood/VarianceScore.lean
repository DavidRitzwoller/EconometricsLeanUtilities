/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Concentration.GaussianChiControl
public import ELU.Analysis.Differentiation.ExponentialTiltDerivative
public import ELU.Probability.Gaussian.Likelihood.VarianceTilt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Differentiation of independent Gaussian variances

The score in direction `(p,q)` is a linear combination of centered
sums of squares. The weight in the expectation is held fixed.
-/

@[expose] public section
open MeasureTheory Real Filter
open scoped Topology
namespace ELU

variable {u v x p q : ℝ} {U V : ℝ → ℝ} {d : ℕ} {W : PairSample d → ℝ}

/-- Directional score for the two diagonal variances. -/
noncomputable def varianceScore (u v p q : ℝ) (z : PairSample d) : ℝ :=
  p / (2*u) * leftChi u z + q / (2*v) * rightChi v z

theorem varianceScore_allMoments (d : ℕ) (hu : 0 < u) (hv : 0 < v) (p q : ℝ) :
    AllMoments (varianceSample d u v) (varianceScore u v p q) :=
  ((leftChi_control d hu hv).allMoments.const_mul _).add
    ((rightChi_control d hu hv).allMoments.const_mul _)

theorem varianceTilt_path (hu : 0 < U x) (hU : ∀ t, HasDerivAt U p t) :
    ContinuousAt (fun t ↦ U x * p / (2 * U t ^ 2)) x ∧
    (∀ᶠ t in 𝓝 x, HasDerivAt (fun y ↦ varianceTilt (U x) (U y))
      (U x * p / (2 * U t ^ 2)) t) ∧ U x * p / (2 * U x ^ 2) = p / (2 * U x) := by
  refine ⟨continuousAt_const.div (continuousAt_const.mul ((hU x).continuousAt.pow 2))
    (by dsimp; positivity), ?_, by field_simp⟩
  filter_upwards [(hU x).continuousAt.eventually (lt_mem_nhds hu)] with t ht
  exact hasDerivAt_varianceTilt _ (hU t) ht

theorem hasDerivAt_varianceSample_integral (hu : 0 < U x) (hv : 0 < V x)
    (hU : ∀ t, HasDerivAt U p t) (hV : ∀ t, HasDerivAt V q t)
    (hW : AllMoments (varianceSample d (U x) (V x)) W) :
    HasDerivAt (fun t ↦ ∫ z, W z ∂varianceSample d (U t) (V t))
      (∫ z, varianceScore (U x) (V x) p q z * W z ∂varianceSample d (U x) (V x)) x := by
  obtain ⟨hc,h1,he1⟩ := varianceTilt_path hu hU
  obtain ⟨he,h2,he2⟩ := varianceTilt_path hv hV
  have hi := hasDerivAt_tilt_integral (a := fun t ↦ varianceTilt (U x) (U t))
    (b := fun t ↦ varianceTilt (V x) (V t)) (leftChi_control d hu hv)
    (rightChi_control d hu hv) hW (varianceTilt_self hu) (varianceTilt_self hv) hc he h1 h2
  have ha : HasDerivAt chiLog 0 (varianceTilt (U x) (U x)) := by
    rw [varianceTilt_self hu]; exact hasDerivAt_chiLog_zero
  have hb : HasDerivAt chiLog 0 (varianceTilt (V x) (V x)) := by
    rw [varianceTilt_self hv]; exact hasDerivAt_chiLog_zero
  have hn := (((ha.comp x h1.self_of_nhds).add
    (hb.comp x h2.self_of_nhds)).const_mul (-(d : ℝ))).exp
  have hh := hn.mul hi
  simp only [Pi.add_apply, Function.comp_apply, varianceTilt_self hu, varianceTilt_self hv,
    he1, he2, zero_mul, mul_zero, zero_add, one_mul, show chiLog 0 = 0 by simp [chiLog],
    Real.exp_zero] at hh
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [(hU x).continuousAt.eventually (lt_mem_nhds hu),
    (hV x).continuousAt.eventually (lt_mem_nhds hv)] with t ht ht'
  exact varianceSample_tilt hu hv ht ht' W

end ELU
