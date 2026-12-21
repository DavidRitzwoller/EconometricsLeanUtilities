/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module


public import ELU.Literature.GaussianTV.Statement
import ELU.Literature.Pinsker.Theorem
import ELU.Analysis.Inequalities.LogVarianceGap
import Mathlib.Tactic.Linarith

/-!
# Gaussian comparison by the entropy bound and the unit bound
-/

@[expose] public section
open MeasureTheory Real Finset
namespace ELU

/-- Devroye, Mehrabian and Reddad, Theorem 1.1, upper bound in
the relative eigenbasis. -/
theorem gaussian_tv_upper (I : Type*) [Fintype I] : GaussianTVUpper I := by
  intro u hu A ha
  let S := ∑ i, (u i - 1) ^ 2
  have hs : 0 ≤ S := by unfold S; positivity
  have hb : |(diagonalNormal u).real A - (diagonalNormal 1).real A| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
      (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  refine le_min (hb.trans (by norm_num)) ?_
  by_cases ht : ∀ i, 1 / 3 ≤ u i
  · have hp := pinsker_exponential (I → ℝ) (diagonalNormal 1) (diagonalNormal u) _
      (measurable_diagonalLogRatio _ _) (diagonalLogRatio_integrable _ (fun i ↦ (hu i).le))
      (diagonalNormal_change (fun _ ↦ one_pos) hu) A ha
    rw [diagonalLogRatio_mean hu] at hp
    have hd : (∑ i, (u i - 1 - log (u i))) ≤ S :=
      sum_le_sum fun i _ ↦ variance_divergence_le_square (ht i)
    exact hp.trans ((sqrt_le_sqrt (by linarith only [hd, hs] :
      (∑ i, (u i - 1 - log (u i))) / 2 / 2 ≤ S)).trans
        (le_mul_of_one_le_left (sqrt_nonneg S) (by norm_num)))
  push Not at ht
  obtain ⟨i, hi⟩ := ht
  have h : (u i - 1) ^ 2 ≤ S :=
    single_le_sum (f := fun i ↦ (u i - 1) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)
  have hk := sqrt_le_sqrt h
  rw [sqrt_sq_eq_abs] at hk
  apply hb.trans
  change 1 ≤ 3 / 2 * √S
  linarith only [hi, hk, neg_le_abs (u i - 1)]

end ELU
