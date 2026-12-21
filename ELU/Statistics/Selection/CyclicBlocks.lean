/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Statistics.Selection.BlockComparison
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Averaging comparisons over cyclic blocks

Averaging over the starting point keeps the marginal weight of
every coordinate exactly uniform. No divisibility is required.
-/

@[expose] public section
open Finset
namespace ELU
variable {m d : ℕ} [NeZero d]

/-- The m successive positions beginning at j, with arithmetic modulo d. -/
def cyclicBlock (hd : m ≤ d) (j : Fin d) : Fin m ↪ Fin d where
  toFun i := j + i.castLE hd
  inj' := by
    intro i k h
    have he : i.castLE hd = k.castLE hd := add_left_cancel h
    exact Fin.ext (congrArg (fun z : Fin d ↦ z.val) he)

theorem sampleMean_cyclic (hm : 0 < m) (hd : m ≤ d) (x : Fin d → ℝ) :
    sampleMean (fun j ↦ sampleMean (fun i ↦ x (cyclicBlock hd j i))) = sampleMean x := by
  have hh (i : Fin m) : (∑ j, x (cyclicBlock hd j i)) = ∑ j, x j :=
    Equiv.sum_comp (Equiv.addRight (i.castLE hd)) x
  unfold sampleMean
  rw [← sum_div, sum_comm]
  simp only [hh, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0)]

theorem sampleMean_loss_cyclic (hm : 0 < m) (hd : m ≤ d) (x : Fin d → ℝ) (t : ℝ) :
    (sampleMean x - t) ^ 2 ≤ sampleMean fun j ↦
      (sampleMean (fun i ↦ x (cyclicBlock hd j i)) - t) ^ 2 := by
  have hh := sampleMean_sq_le (NeZero.pos d)
    (fun j ↦ sampleMean (fun i ↦ x (cyclicBlock hd j i)) - t)
  rw [sampleMean_sub, sampleMean_cyclic hm, sampleMean_const (NeZero.pos d)] at hh
  exact hh

theorem sampleSpread_cyclic (hm : 0 < m) (hd : m ≤ d) (x : Fin d → ℝ) :
    sampleMean (fun j ↦ sampleSpread (fun i ↦ x (cyclicBlock hd j i))) ≤ sampleSpread x := by
  refine le_trans ?_ (sampleMean_cyclic hm hd (fun i ↦ center x i ^ 2)).le
  refine sampleMean_mono fun j ↦ ?_
  let y := fun i ↦ x (cyclicBlock hd j i)
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq
    (sampleMean_sq_sub hm y (sampleMean x)).symm

/-- Both errors of the full sample are controlled by the average block loss. -/
theorem blockLoss_cyclic (hm : 0 < m) (hd : m ≤ d) (x : Fin d → ℝ) (t v : ℝ) :
    blockLoss x t v ≤ sampleMean fun j ↦ blockLoss (fun i ↦ x (cyclicBlock hd j i)) t v := by
  unfold blockLoss
  rw [sampleMean_add]
  refine add_le_add (sampleMean_loss_cyclic hm hd x t) (max_le ?_ ?_)
  · exact (sampleMean_const (NeZero.pos d) 0).symm.le.trans
      (sampleMean_mono (fun _ ↦ le_max_left _ _))
  · have hl := sampleMean_mono (fun j ↦ le_max_right 0
      (v / 8 - sampleSpread (fun i ↦ x (cyclicBlock hd j i))))
    rw [sampleMean_sub, sampleMean_const (NeZero.pos d)] at hl
    exact (sub_le_sub le_rfl (sampleSpread_cyclic hm hd x)).trans hl

end ELU
