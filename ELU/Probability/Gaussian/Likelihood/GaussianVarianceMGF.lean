/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.Gaussian.Likelihood.GaussianVarianceSample
public import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential moments of the centered sums of squares

Exponential tilting is a variance change, so the exact transform
follows by integrating the likelihood ratio. The quadratic estimate
holds on both sides of zero.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
namespace ELU

variable {d : ℕ} {u v s t : ℝ}

/-- Centered sum of squares in the first group after standardization. -/
noncomputable def leftChi (u : ℝ) (z : PairSample d) : ℝ := leftSquares z / u - d

/-- Centered sum of squares in the second group after standardization. -/
noncomputable def rightChi (v : ℝ) (z : PairSample d) : ℝ := rightSquares z / v - d

/-- Log moment generating function of a centered squared standard normal. -/
noncomputable def chiLog (t : ℝ) : ℝ := -t - log (1 - 2 * t) / 2

theorem chiLog_zero : chiLog 0 = 0 := by simp [chiLog]

/-- The local quadratic bound from the rational lower bound on log. -/
theorem chiLog_upper (ht : |t| ≤ 1 / 4) : chiLog t ≤ 4 * t ^ 2 := by
  have h1 : 1 / 2 ≤ 1 - 2 * t := by linarith [(abs_le.mp ht).2]
  have hp : 0 < 1 - 2 * t := by linarith
  have hh : -2 * t - 8 * t ^ 2 ≤ 1 - (1 - 2 * t)⁻¹ := by
    rw [← one_div, le_sub_comm, div_le_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg t)]
  unfold chiLog
  linarith only [hh.trans (Real.one_sub_inv_le_log_of_pos hp)]

theorem varianceLogRatio_tilt (d : ℕ) (hv : 0 < v) (ht : 0 < 1 - 2 * t) (Q : ℝ) :
    varianceLogRatio d v (v / (1 - 2 * t)) Q + d * chiLog t = t * (Q / v - d) := by
  rw [varianceLogRatio, Real.log_div hv.ne' ht.ne', chiLog]
  field_simp
  ring

/-- Exact joint transform of the two centered statistics. -/
theorem varianceSample_chi_mgf (d : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hs : 0 < 1 - 2 * s) (ht : 0 < 1 - 2 * t) :
    (∫ z, exp (s * leftChi u z + t * rightChi v z) ∂varianceSample d u v) =
      exp (d * (chiLog s + chiLog t)) := by
  have he := integral_varianceSample_change hu hv (div_pos hu hs) (div_pos hv ht)
    (fun _ : PairSample d ↦ exp (d * (chiLog s + chiLog t)))
  rw [integral_const, probReal_univ, one_smul] at he
  refine Eq.trans (integral_congr_ae (.of_forall fun z ↦ ?_)) he.symm
  rw [← Real.exp_add, mul_add (d : ℝ), add_add_add_comm,
    varianceLogRatio_tilt d hu hs, varianceLogRatio_tilt d hv ht]
  rfl

theorem varianceSample_chi_integrable (d : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hs : 0 < 1 - 2 * s) (ht : 0 < 1 - 2 * t) :
    Integrable (fun z ↦ exp (s * leftChi u z + t * rightChi v z)) (varianceSample d u v) := by
  by_contra hn
  have he := varianceSample_chi_mgf d hu hv hs ht
  rw [integral_undef hn] at he
  exact (Real.exp_pos _).ne he

/-- The subexponential bounds used for the likelihood scores. -/
theorem varianceSample_chi_bound (d : ℕ) (hu : 0 < u) (hv : 0 < v) (ht : |t| ≤ 1 / 4) :
    (∫ z, exp (t * leftChi u z) ∂varianceSample d u v) ≤ exp (4 * d * t ^ 2) ∧
    (∫ z, exp (t * rightChi v z) ∂varianceSample d u v) ≤ exp (4 * d * t ^ 2) := by
  have ht' : 0 < 1 - 2 * t := by linarith [(abs_le.mp ht).2]
  have h0 : 0 < 1 - 2 * (0 : ℝ) := by norm_num
  have hh : exp (d * chiLog t) ≤ exp (4 * d * t ^ 2) :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (chiLog_upper ht)
      (Nat.cast_nonneg d)).trans_eq (by ring))
  have h1 := varianceSample_chi_mgf d hu hv ht' h0
  have h2 := varianceSample_chi_mgf d hu hv h0 ht'
  simp only [zero_mul, add_zero, zero_add, chiLog_zero] at h1 h2
  exact ⟨h1.trans_le hh, h2.trans_le hh⟩

end ELU
