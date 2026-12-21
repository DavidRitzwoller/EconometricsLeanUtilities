/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.EmpiricalDistributions.EmpiricalCDF
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transferring an empirical distribution across a mean square error
-/

@[expose] public section
open Finset Real
namespace ELU

variable {I : Type*} [Fintype I] {v ε : ℝ}

noncomputable def empiricalMSE (X Y : I → ℝ) :=
  (∑ i, (X i - Y i) ^ 2) / Fintype.card I

theorem empiricalMSE_nonneg (X Y : I → ℝ) : 0 ≤ empiricalMSE X Y :=
  div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

theorem empiricalMSE_comm (X Y : I → ℝ) : empiricalMSE X Y = empiricalMSE Y X := by
  unfold empiricalMSE
  exact congrArg (fun z ↦ z / (Fintype.card I : ℝ))
    (sum_congr rfl fun _ _ ↦ sub_sq_comm _ _)

theorem cdf_indicator_shift (X Y x : ℝ) (hv : 0 < v) (he : 0 < ε) :
    (if X ≤ x * √v then (1 : ℝ) else 0) ≤
      (if Y ≤ (x + ε) * √v then (1 : ℝ) else 0) + (X - Y) ^ 2 / v / ε ^ 2 := by
  have h0 : 0 ≤ (X - Y) ^ 2 / v / ε ^ 2 := by positivity
  split_ifs with hx hy
  · exact le_add_of_nonneg_right h0
  · rw [zero_add, le_div_iff₀ (by positivity), le_div_iff₀ hv, sub_sq_comm]
    have h1 : ε * √v ≤ Y - X := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, sq_sqrt hv.le] at h2
    simpa using h2
  · positivity
  · simpa using h0

theorem empiricalCDF_shift (X Y : I → ℝ) (x : ℝ) (hv : 0 < v) (he : 0 < ε) :
    empiricalCDF X (x * √v) ≤ empiricalCDF Y ((x + ε) * √v) + empiricalMSE X Y / v / ε ^ 2 := by
  have h := div_le_div_of_nonneg_right
    (sum_le_sum (s := univ) fun i _ ↦ cdf_indicator_shift (X i) (Y i) x hv he)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  rw [sum_add_distrib, add_div, ← Finset.sum_div, ← Finset.sum_div] at h
  refine h.trans_eq ?_
  unfold empiricalCDF empiricalMSE
  ring

theorem empiricalCDF_sandwich (X Y : I → ℝ) (x : ℝ) (hv : 0 < v) (he : 0 < ε) :
    empiricalCDF Y ((x - ε) * √v) - empiricalMSE X Y / v / ε ^ 2 ≤ empiricalCDF X (x * √v) ∧
    empiricalCDF X (x * √v) ≤ empiricalCDF Y ((x + ε) * √v) + empiricalMSE X Y / v / ε ^ 2 := by
  refine ⟨sub_le_iff_le_add.mpr ?_, empiricalCDF_shift X Y x hv he⟩
  simpa only [sub_add_cancel, empiricalMSE_comm Y X] using empiricalCDF_shift Y X (x - ε) hv he

end ELU
