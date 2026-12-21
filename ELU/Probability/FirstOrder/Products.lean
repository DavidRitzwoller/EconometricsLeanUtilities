/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FirstOrder.Additive
public import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Locality and projection of additive products

Expanding the two rows places each summand on at most four coordinates.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
namespace ELU.FiniteOrder

variable {Ω E ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → Ω → E}
    {X Y : Ω → ℝ} {i j : ι} {B D T : ℝ} {U Z : ι → Ω → ℝ}

omit [DecidableEq ι] in
theorem local_row_mul (h : Sample μ W) {s : Finset ι} (hs : s.card ≤ 3)
    (mx : Measurable[info W s] X) (tx : MemLp X ∞ μ)
    (hu : ∀ r, Site μ W r D (U r)) (c : ℝ) :
    LocalSum μ W 4 (X * rowSum c U) := by
  classical
  unfold rowSum
  rw [mul_add, Finset.mul_sum]
  refine LocalSum.add (LocalSum.single (hs.trans (by decide)) (mx.mul measurable_const)
    ((tx.mul (r := ∞) (memLp_const (p := ∞) c)).mono_exponent le_top)) (LocalSum.sum ?_)
  intro r _
  have hc : (insert r s).card ≤ 4 := (card_insert_le _ _).trans (Nat.succ_le_succ hs)
  exact LocalSum.single hc ((mx.mono (info_mono (subset_insert _ _)) le_rfl).mul
    ((hu r).meas.mono (info_mono (singleton_subset_iff.mpr (mem_insert_self _ _))) le_rfl))
    ((tx.mul (r := ∞) ((hu r).top h)).mono_exponent le_top)

omit [DecidableEq ι] in
theorem product_local (h : Sample μ W) (hx : Site μ W i B X) (hy : Site μ W j B Y)
    (hu : ∀ r, Site μ W r D (U r)) (hz : ∀ r, Site μ W r D (Z r)) (c d : ℝ) :
    LocalSum μ W 4 (X * rowSum c U * (Y * rowSum d Z)) := by
  classical
  have m : Measurable[info W {i, j}] (X * Y) :=
    (hx.meas.mono (info_mono (by simp)) le_rfl).mul
      (hy.meas.mono (info_mono (by simp)) le_rfl)
  have t : MemLp (X * Y) ∞ μ := (hx.top h).mul (hy.top h)
  have hc : ({i, j} : Finset ι).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  rw [show X * rowSum c U * (Y * rowSum d Z) = X * Y * rowSum c U * rowSum d Z by ring]
  unfold rowSum
  rw [mul_add (X * Y), Finset.mul_sum, add_mul, Finset.sum_mul]
  refine LocalSum.add (local_row_mul h (hc.trans (by decide)) (m.mul measurable_const)
    (t.mul (memLp_const (p := ∞) c)) hz d) (LocalSum.sum ?_)
  intro r _
  have hc' : (insert r ({i, j} : Finset ι)).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ hc)
  exact local_row_mul h hc' ((m.mono (info_mono (subset_insert _ _)) le_rfl).mul
    ((hu r).meas.mono (info_mono (by simp)) le_rfl)) (t.mul ((hu r).top h)) hz d

theorem project_site_row (h : Sample μ W) (hx : Site μ W i B X)
    (hu : ∀ r, Site μ W r D (U r)) (c : ℝ) :
    μ[X * rowSum c U | others W i] =ᵐ[μ] fun _ ↦ ∫ w, X w * U i w ∂μ := by
  rw [row_split c U i, mul_add]
  have tx := hx.top h
  have tr := rest_top h hu c i
  have ea := condExp_indep_eq (h.le {i}) (h.le (univ.erase i))
    (hx.meas.mul (hu i).meas).stronglyMeasurable
    (h.indep.indepFun_finset {i} (univ.erase i) (by simp) h.meas)
  have eb := project_mul h hx.meas (rest_meas hu c i) tx tr
  rw [hx.zero, zero_smul] at eb
  refine (condExp_add ((tx.mul (r := ∞) ((hu i).top h)).integrable le_top)
    ((tx.mul (r := ∞) tr).integrable le_top) _).trans ?_
  filter_upwards [ea, eb] with w ew ev
  rw [Pi.add_apply, ew, ev, Pi.zero_apply, add_zero]
  rfl

end ELU.FiniteOrder
