/-
Copyright (c) 2026 David Ritzwoller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ritzwoller
-/
module

public import ELU.Probability.FirstOrder.Products
public import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Projection of off-diagonal products

Each single projection is a sum of two omitted rows and a constant, times the other score.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
namespace ELU.FiniteOrder

variable {Ω E ι : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → Ω → E}
    {X Y : Ω → ℝ} {i j : ι} {B D T : ℝ} {U Z : ι → Ω → ℝ}

theorem project_triple (h : Sample μ W) (hx : Site μ W i B X)
    (hu : ∀ r, Site μ W r D (U r)) (hz : ∀ r, Site μ W r D (Z r)) (c d : ℝ) :
    μ[X * rowSum c U * rowSum d Z | others W i] =ᵐ[μ]
      ((∫ w, X w * U i w ∂μ) • rest d Z i + (∫ w, X w * Z i w ∂μ) • rest c U i) +
        (fun _ ↦ ∫ w, X w * U i w * Z i w ∂μ) := by
  let R := rest c U i
  let S := rest d Z i
  have tr := rest_top h hu c i
  have ts := rest_top h hz d i
  have mr := rest_meas hu c i
  have ms := rest_meas hz d i
  have tx := hx.top h
  have ta : MemLp (X * U i) ∞ μ := tx.mul ((hu i).top h)
  have tb : MemLp (X * Z i) ∞ μ := tx.mul ((hz i).top h)
  have ia := (ta.mul (r := ∞) ts).integrable le_top
  have ib := (tb.mul (r := ∞) tr).integrable le_top
  have ic := (ta.mul (r := ∞) ((hz i).top h)).integrable le_top
  have id' := (tx.mul (r := ∞) (tr.mul (r := ∞) ts)).integrable le_top
  have ea := project_mul h (hx.meas.mul (hu i).meas) ms ta ts
  have eb := project_mul h (hx.meas.mul (hz i).meas) mr tb tr
  have ec := condExp_indep_eq (h.le {i}) (h.le (univ.erase i))
    ((hx.meas.mul (hu i).meas).mul (hz i).meas).stronglyMeasurable
    (h.indep.indepFun_finset {i} (univ.erase i) (by simp) h.meas)
  have ed := project_mul h hx.meas (mr.mul ms) tx (tr.mul ts)
  rw [hx.zero, zero_smul] at ed
  have e : X * rowSum c U * rowSum d Z =
      (X * U i * S + X * Z i * R) + X * U i * Z i + X * (R * S) := by
    rw [row_split c U i, row_split d Z i]
    unfold R S
    ring
  rw [e]
  refine (condExp_add ((ia.add ib).add ic) id' _).trans
    (((condExp_add (ia.add ib) ic _).trans
      (((condExp_add ia ib _).trans (ea.add eb)).add ec)).add ed |>.trans ?_)
  rw [add_zero]
  exact EventuallyEq.rfl

theorem project_pair (h : Sample μ W) (hne : i ≠ j)
    (hx : Site μ W i B X) (hy : Site μ W j B Y)
    (hu : ∀ r, Site μ W r D (U r)) (hz : ∀ r, Site μ W r D (Z r)) (c d : ℝ) :
    μ[X * rowSum c U * (Y * rowSum d Z) | others W i] =ᵐ[μ]
      Y * (((∫ w, X w * U i w ∂μ) • rest d Z i + (∫ w, X w * Z i w ∂μ) • rest c U i) +
        (fun _ ↦ ∫ w, X w * U i w * Z i w ∂μ)) := by
  have t : MemLp (X * rowSum c U * rowSum d Z) ∞ μ :=
    ((hx.top h).mul (r := ∞) (row_top h hu c)).mul (row_top h hz d)
  rw [show X * rowSum c U * (Y * rowSum d Z) = Y * (X * rowSum c U * rowSum d Z) by ring]
  exact (condExp_mul_of_stronglyMeasurable_left (hy.away hne.symm).stronglyMeasurable
    (((hy.top h).mul (r := ∞) t).integrable le_top) (t.integrable le_top)).trans
    ((EventuallyEq.rfl : Y =ᵐ[μ] Y).mul (project_triple h hx hu hz c d))

theorem project_site_rest (h : Sample μ W) (hne : i ≠ j)
    (hy : Site μ W j B Y) (hu : ∀ r, Site μ W r D (U r)) (c : ℝ) :
    μ[Y * rest c U i | others W j] =ᵐ[μ] fun _ ↦ ∫ w, Y w * U j w ∂μ := by
  have e := project_site_row h hy hu c
  rw [row_split c U i, mul_add] at e
  have ea := project_mul h hy.meas ((hu i).away hne) (hy.top h) ((hu i).top h)
  rw [hy.zero, zero_smul] at ea
  have eb := condExp_add (((hy.top h).mul (r := ∞) ((hu i).top h)).integrable le_top)
    (((hy.top h).mul (r := ∞) (rest_top h hu c i)).integrable le_top) (others W j)
  filter_upwards [e, ea, eb] with w ew aw bw
  rw [bw, Pi.add_apply, aw, Pi.zero_apply, zero_add] at ew
  exact ew

theorem project_linear (h : Sample μ W) (hne : i ≠ j)
    (hy : Site μ W j B Y) (hu : ∀ r, Site μ W r D (U r))
    (hz : ∀ r, Site μ W r D (Z r)) (c d a b e : ℝ) :
    ∃ v : ℝ, μ[Y * ((a • rest c U i + b • rest d Z i) + (fun _ ↦ e)) | others W j]
      =ᵐ[μ] fun _ ↦ v := by
  have t := hy.top h
  have ta := ((t.mul (r := ∞) (rest_top h hu c i))).const_smul a |>.integrable le_top
  have tb := ((t.mul (r := ∞) (rest_top h hz d i))).const_smul b |>.integrable le_top
  have te := (t).const_smul e |>.integrable le_top
  have ea := project_site_rest h hne hy hu c
  have eb := project_site_rest h hne hy hz d
  have ee := condExp_indep_eq (h.le {j}) (h.le (univ.erase j)) hy.meas.stronglyMeasurable
    (h.indep.indepFun_finset {j} (univ.erase j) (by simp) h.meas)
  rw [show Y * ((a • rest c U i + b • rest d Z i) + (fun _ ↦ e)) =
    a • (Y * rest c U i) + b • (Y * rest d Z i) + e • Y by
      ext w
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      ring]
  refine ⟨a * (∫ w, Y w * U j w ∂μ) + b * (∫ w, Y w * Z j w ∂μ) +
    e * (∫ w, Y w ∂μ), (condExp_add (ta.add tb) te _).trans ?_⟩
  exact ((condExp_add ta tb _).trans
    (((condExp_smul _ _ _).trans (ea.const_smul a)).add
      ((condExp_smul _ _ _).trans (eb.const_smul b)))).add
    ((condExp_smul _ _ _).trans (ee.const_smul e))

/-- Integrating out the two score coordinates leaves a deterministic number. -/
theorem pair_constant (h : Sample μ W) (hne : i ≠ j)
    (hx : Site μ W i B X) (hy : Site μ W j B Y)
    (hu : ∀ r, Site μ W r D (U r)) (hz : ∀ r, Site μ W r D (Z r)) (c d : ℝ) :
    ∃ v : ℝ, μ[μ[X * rowSum c U * (Y * rowSum d Z) | others W i] | others W j]
      =ᵐ[μ] fun _ ↦ v := by
  obtain ⟨v, hv⟩ := project_linear h hne hy hz hu d c (∫ w, X w * U i w ∂μ)
    (∫ w, X w * Z i w ∂μ) (∫ w, X w * U i w * Z i w ∂μ)
  exact ⟨v, (condExp_congr_ae (project_pair h hne hx hy hu hz c d)).trans hv⟩

end ELU.FiniteOrder
