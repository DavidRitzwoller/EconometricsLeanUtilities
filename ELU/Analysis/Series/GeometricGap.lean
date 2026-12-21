/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sum of a series with a gap after its first-order term
-/

@[expose] public section
open Finset
namespace ELU

theorem abs_hasSum_gap {f : ℕ → ℝ} {a b r : ℝ} {L : ℕ} (h : HasSum f a)
    (hL : 1 ≤ L) (hz : f 0 = 0) (ho : |f 1| ≤ b)
    (he : ∀ j, 2 ≤ j → j ≤ L → f j = 0)
    (ht : ∀ j, L < j → |f j| ≤ (1 / 2 : ℝ) ^ j * r) :
    |a| ≤ b + (1 / 2 : ℝ) ^ L * r := by
  have hi : ∑ i ∈ range (L + 1), f i = f 1 := by
    refine sum_eq_single_of_mem 1 (mem_range.mpr (by omega)) fun i hi hn ↦ ?_
    rw [mem_range] at hi
    by_cases h0 : i = 0
    · exact h0 ▸ hz
    exact he i (by omega) (by omega)
  have hs := (hasSum_nat_add_iff' (L + 1)).mpr h
  rw [hi] at hs
  have hg : HasSum (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + (L + 1)) * r) ((1 / 2 : ℝ) ^ L * r) := by
    simp only [pow_add]
    convert (hasSum_geometric_two.mul_right ((1 / 2 : ℝ) ^ L * (1 / 2))).mul_right r using 1
    · simp
    · ring
  have hb : |a - f 1| ≤ (1 / 2 : ℝ) ^ L * r := by
    rw [abs_le]
    constructor
    · exact neg_le.mp (hasSum_le (fun i ↦ neg_le_abs _ |>.trans (ht _ (by omega))) hs.neg hg)
    · exact hasSum_le (fun i ↦ (le_abs_self _).trans (ht _ (by omega))) hs hg
  calc
    |a| = |f 1 + (a - f 1)| := by rw [add_comm, sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add ho hb)

end ELU
