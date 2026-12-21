/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Likelihood.GaussianVarianceMGF
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Variance changes as exponential tilts

The coefficient of the centered sum of squares vanishes at the
reference variance. The normalization has derivative zero there.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology
namespace ELU

variable {u v s t x p : ℝ} {U : ℝ → ℝ} {d : ℕ}

/-- Coefficient of the centered sum of squares for a variance change. -/
noncomputable def varianceTilt (u s : ℝ) : ℝ := (1 - u / s) / 2

theorem varianceTilt_self (hu : 0 < u) : varianceTilt u u = 0 := by
  simp [varianceTilt, hu.ne']

theorem varianceLogRatio_eq_tilt (hu : 0 < u) (hs : 0 < s) (d : ℕ) (Q : ℝ) :
    varianceLogRatio d u s Q =
      varianceTilt u s * (Q / u - d) - d * chiLog (varianceTilt u s) := by
  have he : 1 - 2 * varianceTilt u s = u / s := by unfold varianceTilt; ring
  have hh := varianceLogRatio_tilt d hu (show 0 < 1 - 2 * varianceTilt u s by
    rw [he]; positivity) Q
  rw [he, div_div_eq_mul_div, mul_div_cancel_left₀ _ hu.ne'] at hh
  exact eq_sub_of_add_eq hh

/-- The derivative when the new variance follows a differentiable path. -/
theorem hasDerivAt_varianceTilt (u : ℝ) (h : HasDerivAt U p x) (hp : 0 < U x) :
    HasDerivAt (fun y ↦ varianceTilt u (U y)) (u * p / (2 * U x ^ 2)) x := by
  have ha := (hasDerivAt_const x u).div h hp.ne'
  exact ((ha.const_sub 1).div_const 2).congr_deriv (by ring)

theorem hasDerivAt_chiLog_zero : HasDerivAt chiLog 0 0 := by
  have ht := hasDerivAt_id' (0 : ℝ)
  have hl := ((ht.const_mul 2).const_sub 1).log (by norm_num)
  exact (ht.neg.sub (hl.div_const 2)).congr_deriv (by norm_num)

/-- Factor the normalized likelihood into a scalar normalizer and a
two-statistic exponential tilt. -/
theorem varianceSample_tilt (hu : 0 < u) (hv : 0 < v) (hs : 0 < s) (ht : 0 < t)
    (f : PairSample d → ℝ) :
    (∫ z, f z ∂varianceSample d s t) =
      exp (-(d : ℝ) * (chiLog (varianceTilt u s) + chiLog (varianceTilt v t))) *
      ∫ z, exp (varianceTilt u s * leftChi u z + varianceTilt v t * rightChi v z) *
        f z ∂varianceSample d u v := by
  rw [integral_varianceSample_change hu hv hs ht, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← Real.exp_add, varianceLogRatio_eq_tilt hu hs,
    varianceLogRatio_eq_tilt hv ht]
  unfold leftChi rightChi
  congr 2
  ring

end ELU
