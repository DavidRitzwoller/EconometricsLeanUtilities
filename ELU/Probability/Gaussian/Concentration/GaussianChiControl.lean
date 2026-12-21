/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Likelihood.GaussianVarianceMGF
public import ELU.Probability.Moments.LocalQuadraticMGF
import Mathlib.Tactic.Linarith

/-!
# Local transform estimates for the two diagonal likelihood scores
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace ELU

variable {u v : ℝ}

theorem leftChi_control (d : ℕ) (hu : 0 < u) (hv : 0 < v) :
    LocalQuadraticMGF (varianceSample d u v) (leftChi u) d := by
  intro t ht
  refine ⟨?_, (varianceSample_chi_bound d hu hv ht).1⟩
  simpa only [zero_mul, add_zero] using varianceSample_chi_integrable d hu hv
    (by linarith [(abs_le.mp ht).2] : 0 < 1 - 2 * t) (by norm_num : 0 < 1 - 2 * (0 : ℝ))

theorem rightChi_control (d : ℕ) (hu : 0 < u) (hv : 0 < v) :
    LocalQuadraticMGF (varianceSample d u v) (rightChi v) d := by
  intro t ht
  refine ⟨?_, (varianceSample_chi_bound d hu hv ht).2⟩
  simpa only [zero_mul, zero_add] using varianceSample_chi_integrable d hu hv
    (by norm_num : 0 < 1 - 2 * (0 : ℝ)) (by linarith [(abs_le.mp ht).2] : 0 < 1 - 2 * t)

theorem allMoments_leftSquares (d : ℕ) (hu : 0 < u) (hv : 0 < v) :
    AllMoments (varianceSample d u v) leftSquares := by
  have hh := ((leftChi_control d hu hv).allMoments.add (allMoments_const d)).const_mul u
  simpa only [leftChi, sub_add_cancel, mul_div_cancel₀ _ hu.ne'] using hh

theorem allMoments_rightSquares (d : ℕ) (hu : 0 < u) (hv : 0 < v) :
    AllMoments (varianceSample d u v) rightSquares := by
  have hh := ((rightChi_control d hu hv).allMoments.add (allMoments_const d)).const_mul v
  simpa only [rightChi, sub_add_cancel, mul_div_cancel₀ _ hv.ne'] using hh

end ELU
